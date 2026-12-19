"""Local replay only. All inputs live under the data root except optional weights."""

from collections import Counter
import csv
import hashlib
from itertools import islice
import json
import math
import os
from pathlib import Path
import re
import runpy
import sys
import unicodedata

import numpy as np
import pyarrow as pa
from pyarrow import ipc
from tokenizers import Tokenizer

from feedback import ablate

pa.set_cpu_count(1)
pa.set_io_thread_count(1)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def batches(path):
    with path.open("rb") as stream:
        reader = ipc.open_file(stream)
        for i in range(reader.num_record_batches):
            yield reader.get_batch(i)


def lookup(ids, keys):
    position = np.minimum(np.searchsorted(ids, keys), len(ids) - 1)
    return position, ids[position] == keys


def ablation(path, ids, soma, polarity, groups, activity):
    # Stratified analogue of the visual, intermediate and descending
    # populations. Take the strongest bodies per stratum before seeing edges.
    def strongest(label, count):
        pool = np.flatnonzero((groups == label) & (activity > 0) & soma.any(axis=1))
        if len(pool) < count:
            raise ValueError("insufficient annotated hubs for " + label)
        return pool[np.argsort(-activity[pool], kind="stable")[:count]]

    selected = np.sort(np.concatenate([strongest("visual_projection", 736),
                                      strongest("cb_intrinsic", 263),
                                      strongest("descending_neuron", 25)]))
    z_order = np.argsort(soma[selected, 2], kind="stable")
    by_z = selected[z_order]
    rank = np.argsort(z_order)
    subset = ids[selected]
    weights = Counter()
    for batch in batches(path):
        src, keep = lookup(subset, batch.column("body_pre").to_numpy())
        if not keep.any():
            continue
        dst, match = lookup(subset, batch.column("body_post").to_numpy()[keep])
        i, j = rank[src[keep][match]], rank[dst[match]]
        w = batch.column("weight").to_numpy()[keep][match]
        for a, b, count in zip(i.tolist(), j.tolist(), w.tolist()):
            weights[a, b] += int(count)
    return ablate(weights, polarity[by_z].tolist(),
                  np.flatnonzero(groups[by_z] == "visual_projection").tolist(),
                  np.flatnonzero(groups[by_z] == "descending_neuron").tolist())


def connectome(root):
    folder = root / "hf-datasets/flyem-male-cns-v1"
    id_chunks, coordinates, labels = [], [], []
    for batch in batches(folder / "body-annotations-male-cns-v1.0-minconf-0.5.feather"):
        id_chunks.append(batch.column("bodyId").to_numpy().copy())
        coordinates.extend(s if s and None not in s else (0, 0, 0)
                           for s in batch.column("somaLocation").to_pylist())
        labels.extend(batch.column("superclass").to_pylist())

    ids = np.concatenate(id_chunks)
    order = np.argsort(ids)
    ids, xyz = ids[order], np.asarray(coordinates, dtype=float)[order]
    group = np.asarray(labels, dtype=object)[order]
    del id_chunks, coordinates, labels
    n = len(ids)
    conf, totals = np.zeros((2, n))
    signs = np.zeros(n, dtype=int)
    nt_count = 0
    # A presynaptic sign convention for this ablation. Glutamate polarity
    # depends on receptor context, which is unavailable at this resolution.
    sign_map = {"acetylcholine": 1, "gaba": -1, "glutamate": -1}
    for batch in batches(folder / "body-neurotransmitters-male-cns-v1.0.feather"):
        nt_count += batch.num_rows
        idx, keep = lookup(ids, batch.column("body").to_numpy())
        idx = idx[keep]
        conf[idx] = np.nan_to_num(batch.column("predicted_nt_confidence").to_numpy(False)[keep])
        totals[idx] = np.nan_to_num(batch.column("total_nt_predictions").to_numpy(False)[keep])
        signs[idx] = [sign_map.get(s, 0) for s in batch.column("consensus_nt").filter(keep).to_pylist()]

    path = folder / "connectome-weights-male-cns-v1.0-minconf-0.5-significant-only.feather"
    pairs = 0
    degree, strength, energy, peak = np.zeros((4, 2, n))
    for batch in batches(path):
        pairs += batch.num_rows
        for side, key in enumerate(("body_pre", "body_post")):
            idx, keep = lookup(ids, batch.column(key).to_numpy())
            idx = idx[keep]
            w = batch.column("weight").to_numpy()[keep].astype(float)
            np.add.at(degree[side], idx, 1)
            np.add.at(strength[side], idx, w)
            np.add.at(energy[side], idx, w ** 2)
            np.maximum.at(peak[side], idx, w)

    if (pairs, n, nt_count) != (25568639, 211577, 1835518):
        raise ValueError("incomplete MaleCNS tables")
    activity = strength.sum(axis=0)
    graph = ablation(path, ids, xyz, signs, group, activity)
    candidates = np.flatnonzero(xyz.any(axis=1) & (activity > 0))
    hubs = candidates[np.argsort(-activity[candidates], kind="stable")[:512]]
    h = hubs[np.argsort(xyz[hubs, 2], kind="stable")]
    mean_out, mean_in = strength[:, h] / np.maximum(1, degree[:, h])
    cloud = np.column_stack([
        xyz[h], *(np.log1p(m[:, h].T) for m in (degree, strength, peak, energy)),
        (energy[:, h] / np.maximum(1, strength[:, h] ** 2)).T,
        (strength[0, h] - strength[1, h]) / activity[h], mean_out,
        conf[h] * np.log(2 + totals[h]) + 0.01 * mean_in,
    ])
    return cloud, {"source": folder.name, "axis": "soma z", "body_pairs": pairs,
                   "annotations": n, "nt_records": nt_count, "ablation": graph}


def exoplanets(root):
    path = (root / "hf-datasets/wave9-fly-connectome-exoplanets-20261125/clones"
            / "exoplanets-frontier/results/eumemic_gaia_dr4_readiness.csv")
    rows = []
    with path.open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream):
            try:
                period, depth, radius, star = [math.log(float(row[k])) for k in
                                               ("P_d", "depth_ppm", "Rp_Re", "Rstar")]
                tsm, contrast, pm = [math.log1p(max(float(row[k] or 0), 0)) for k in
                                     ("TSM", "contratio", "pm_masyr")]
                ra, dec = [math.radians(float(row[k])) for k in ("ra_2026", "dec_2026")]
                data = [period, depth, radius, float(row["Teq_K"]), tsm, float(row["Tmag"]),
                        float(row["Teff"]), star, contrast, math.cos(ra), math.sin(ra),
                        math.sin(dec), pm, float(row["ruwe"] or 1) + .001 * float(row["priority_score"] or 0)]
            except ValueError:
                continue
            if all(map(math.isfinite, data)):
                rows.append(data)
    rows.sort(key=lambda r: r[0])
    return np.array(rows), {"source": path.name, "axis": "orbital period",
                            "source_sha256": sha256(path.read_bytes())}


def tensors(stream):
    """Return an indexed reader. Sparse embedding rows are sought individually."""
    length = int.from_bytes(stream.read(8), "little")
    if not 0 < length <= 8 * 1024 ** 2:
        raise ValueError("invalid tensor header length")
    header = json.loads(stream.read(length))

    def read(name, rows=None):
        info = header[name]
        begin, end = info["data_offsets"]
        shape = tuple(info["shape"])
        dtype = np.dtype({"BF16": "<u2", "F16": "<f2", "F32": "<f4"}[info["dtype"]])
        if end - begin != math.prod(shape) * dtype.itemsize or begin < 0:
            raise ValueError("invalid tensor size")

        def decode(offset, count):
            stream.seek(8 + length + begin + offset * dtype.itemsize)
            x = np.frombuffer(stream.read(count * dtype.itemsize), dtype=dtype, count=count)
            if info["dtype"] == "BF16":
                x = (x.astype(np.uint32) << 16).view(np.float32)
            return x.astype(float)

        if rows is None:
            if math.prod(shape) > 4_000_000:
                raise ValueError("large table requires sparse row selection")
            return decode(0, math.prod(shape)).reshape(shape)
        if len(shape) != 2 or not 0 <= min(rows) <= max(rows) < shape[0]:
            raise IndexError("invalid embedding rows")
        result = np.empty((len(rows), shape[1]))
        for i, row in enumerate(rows):
            result[i] = decode(row * shape[1], shape[1])
        return result

    return read


def snapshot(root, model, revision):
    return root / ".cache/huggingface/hub" / ("models--" + model.replace("/", "--")) / "snapshots" / revision


def lexical_profile(root, passages):
    """Surface trigram counts for a fixed Bayt root panel. No morphological inference."""
    path = root / "hf-datasets/bayt-al-hikma-ref/arabic-lexicon/arabic_lexicon_certificate.json"
    panel = json.loads(path.read_bytes())["pillar3_two_layer_projection_defect"]["per_root"]
    alphabet = str.maketrans("ftrqsbHlkwEmdzjnxA", "فترقسبحلكوعمدزجنخا")
    probes = [record["root"].translate(alphabet) for record in panel]
    counts = Counter()
    for _, text in passages:
        plain = "".join(c for c in unicodedata.normalize("NFKD", text)
                        if unicodedata.category(c) != "Mn")
        for word in re.findall("[ء-غف-ي]+", plain):
            counts.update(word[i:i + 3] for i in range(len(word) - 2))
    return {"trigrams": counts.total(), "distinct": len(counts),
            "root_spelling_counts": {k: counts[k] for k in probes},
            "panel_sha256": sha256(path.read_bytes())}


def heritage(root):
    folder = root / "hf-datasets/islamic-scientific-heritage-text"
    qdl = folder / "catalogs_and_indexes/british_library_qdl_master_catalog/bl_qdl_master_catalog.jsonl"
    selected = []
    with qdl.open(encoding="utf-8") as stream:
        for record in map(json.loads, stream):
            fields = ("category_name_ar", "date_text", "description")
            text = "passage: " + " ".join(record[k] for k in fields)
            selected.append(("00_qdl_" + record["category_code"], text[:1024], "QDL"))
    authors = ("al_biruni", "ibn_al_nafis", "al_tusi")
    for path in sorted(folder.glob("0*/**/*.jsonl")):
        discipline, collection = path.relative_to(folder).parts[:2]
        author = next((key for key in authors if key in collection), "other")
        with path.open(encoding="utf-8") as stream:
            for line in islice(stream, 8):
                if not line.strip():
                    continue
                body = " ".join(v for v in json.loads(line).values() if isinstance(v, str))
                if len(body) >= 40:
                    selected.append((discipline, "passage: " + body[:1024], author))
        if len(selected) >= 384:
            break
    selected.sort(key=lambda p: p[0])
    selected = selected[:384]
    counts = Counter(key for _, _, key in selected)
    if counts["QDL"] != 192 or any(not counts[key] for key in authors):
        raise ValueError("missing catalogue or author stratum")
    passages = [(discipline, text) for discipline, text, _ in selected]
    revision = "614241f622f53c4eeff9890bdc4f31cfecc418b3"
    directory = snapshot(root, "intfloat/multilingual-e5-small", revision)
    tokenizer = Tokenizer.from_file(str(directory / "tokenizer.json"))
    encoded = [tokenizer.encode(text).ids[:256] for _, text in passages]
    rows = sorted({idx for tokens in encoded for idx in tokens})
    position = {idx: i for i, idx in enumerate(rows)}
    with (directory / "model.safetensors").open("rb") as stream:
        read = tensors(stream)
        embeddings = read("embeddings.word_embeddings.weight", rows)
        scale, bias = read("embeddings.LayerNorm.weight"), read("embeddings.LayerNorm.bias")
    # Lexical embedding proxy, without contextual encoder layers or PCA.
    pooled = np.stack([embeddings[[position[i] for i in ids]].mean(axis=0) for ids in encoded])
    normalized = (pooled - pooled.mean(axis=1, keepdims=True)) / np.sqrt(pooled.var(axis=1, keepdims=True) + 1e-5)
    subbands = (normalized * scale + bias).reshape(len(encoded), 16, 24).mean(axis=2)
    return subbands, {
        "source": folder.name, "axis": "QDL category then discipline and source order",
        "e5_revision": revision, "unique_tokens": len(rows),
        "qdl_records": counts["QDL"], "source_record_counts": dict(counts),
        "passages_sha256": sha256(json.dumps(passages).encode()),
        "lexical": lexical_profile(root, passages),
    }


def value_diagnostics(v):
    """Per head, compute lag-one cosine and the non-DC power share up to 1/16 cycles/token."""
    norm = np.linalg.norm
    denom = norm(v[1:], axis=(0, 2)) * norm(v[:-1], axis=(0, 2))
    lag = (v[1:] * v[:-1]).sum(axis=(0, 2)) / denom
    power = (abs(np.fft.rfft(v, axis=0)) ** 2).sum(axis=-1)
    power[1:-1] *= 2  # Even token count, with a single Nyquist bin.
    low = power[1:len(v) // 16 + 1].sum(axis=0) / power[1:].sum(axis=0)
    return np.column_stack((lag, low)).round(7).tolist()


def activations(root):
    """Causal grouped-query attention with split-half RoPE and a SwiGLU MLP."""
    override = os.environ.get("CONTINUUM_MODEL_DIR")
    if override:
        directory, model, layers = Path(override), "SmolLM2-135M", 30
    else:
        model, layers = "SmolLM2-360M", 2
        directory = snapshot(root, "HuggingFaceTB/" + model, "f8027fd0eaeea54caa13c31d31b9fdc459c38b49")
    config = json.loads((directory / "config.json").read_bytes())
    tokenizer = Tokenizer.from_file(str(directory / "tokenizer.json"))
    text = (root / "hf-datasets/bayt-al-hikma-ref/README.md").read_text(encoding="utf-8")
    tokens = tokenizer.encode(text).ids[:384]
    heads, kv = config["num_attention_heads"], config["num_key_value_heads"]
    width = config["hidden_size"] // heads
    n = len(tokens)
    if (n != 384 or width != 64 or config.get("rope_interleaved", False)
            or (override and (heads, kv, config["num_hidden_layers"]) != (9, 3, 30))):
        raise ValueError("incompatible SmolLM2 configuration")
    phase = np.arange(n)[:, None, None] * config["rope_theta"] ** (-np.arange(0, width, 2) / width)
    cos, sin = np.cos(phase), np.sin(phase)
    mask = np.triu(np.full((n, n), -np.inf), k=1)
    losses, values = [], []
    weight_file = directory / "model.safetensors"
    with weight_file.open("rb") as stream:
        read = tensors(stream)
        x = read("model.embed_tokens.weight", tokens)

        def rope(h):
            a, b = np.split(h, 2, axis=-1)
            return np.concatenate([a * cos - b * sin, b * cos + a * sin], axis=-1)

        def norm(h, name):
            scale = read(prefix + name + ".weight")
            return h * scale / np.sqrt((h * h).mean(axis=-1, keepdims=True) + config["rms_norm_eps"])

        def project(h, name):
            # Per-output symmetric four-bit reconstruction. Keep the forward pass unquantized.
            w = read(prefix + name + "_proj.weight")
            step = np.maximum(np.max(abs(w), axis=1, keepdims=True) / 7, 1e-30)
            error = w - step * np.rint(w / step)
            losses.append(float(np.sum(error ** 2) / np.sum(w ** 2)))
            return h @ w.T

        for layer in range(layers):
            prefix = f"model.layers.{layer}."
            h = norm(x, "input_layernorm")
            q = rope(project(h, "self_attn.q").reshape(n, heads, width))
            k = rope(project(h, "self_attn.k").reshape(n, kv, width))
            v = project(h, "self_attn.v").reshape(n, kv, width)
            values.append(value_diagnostics(v))
            out = np.empty_like(q)
            for i in range(heads):
                j = i // (heads // kv)
                scores = q[:, i] @ k[:, j].T / math.sqrt(width) + mask
                prob = np.exp(scores - scores.max(axis=1, keepdims=True))
                out[:, i] = (prob / prob.sum(axis=1, keepdims=True)) @ v[:, j]
            x += project(out.reshape(n, -1), "self_attn.o")
            h = norm(x, "post_attention_layernorm")
            gate = project(h, "mlp.gate")
            x += project(gate / (1 + np.exp(-gate)) * project(h, "mlp.up"), "mlp.down")

    if not np.isfinite(x).all() or len(losses) != layers * 7 or not np.isfinite(losses).all():
        raise ArithmeticError("invalid replay")
    # Keep actual rotation partners adjacent. V is unrotated.
    pairs = np.stack((k[:, 0, :16], k[:, 0, 32:48]), axis=-1).reshape(n, 32)
    with weight_file.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    return pairs, {
        "source": model, "weights_sha256": digest, "axis": "causal token",
        "layers": layers, "last_v_rms": float(np.sqrt(np.mean(v ** 2))),
        "v_lag_cos_low_power_share_by_layer_head": values,
        "last_v_lag_cos": float(np.sum(v[1:] * v[:-1]) / (np.linalg.norm(v[1:]) * np.linalg.norm(v[:-1]))),
        "tokens_sha256": sha256(np.asarray(tokens, dtype="<i4").tobytes()),
        "projection_order": ["q", "k", "v", "o", "gate", "up", "down"],
        "relative_q4_weight_mse": np.reshape(losses, (layers, 7)).tolist(),
    }


def diagnostics(root):
    table = root / "Projects/pc-wsc-rope-dpcm/studies/rope_dpcm/results/smollm.json"
    weights = root / "Projects/siliquant-gguf/benchmarks/pcwsc-w-smollm2-135m.json"
    kv, metrics = json.loads(table.read_bytes()), json.loads(weights.read_bytes())
    loss = metrics["block_loss"]
    if (kv["model"] != metrics["model"] or kv["revision"] != metrics["revision"]
            or len(kv["diagnostics"]["layers"]) != 30
            or loss["changed_vs_rtn"]["full_text"] != 210):
        raise ValueError("incompatible SmolLM2 results")
    keys = ("raw", "rho", "alpha", "r2", "r2_channel", "bias_energy")
    heads = [[row[k] for k in keys] for row in kv["diagnostics"]["heads"]]
    return np.array(heads), {
        "source": kv["model"], "revision": kv["revision"], "axis": "layer then KV head",
        "source_sha256": sha256(table.read_bytes()), "weights_report_sha256": sha256(weights.read_bytes()),
        "aggregate_block_loss": loss,
    }


def brillouin(root):
    """Evaluate the smallest Bloch eigenvalue of each prestressed cell on a 4x4 phase grid."""
    repo = root / "Projects/verge-stability"
    sys.path.insert(0, str(repo))
    try:
        from verge.lattices import study_cases
        from verge.symbol import symbol
    finally:
        sys.path.pop(0)
    grid = np.pi * np.asarray([(2 * a / 7 - 1, 2 * b / 5 - .5)
                               for a in range(1, 5) for b in range(4)])
    rows, counts = [], Counter()
    for name, _, cell, stiffness in study_cases():
        blocks = symbol(cell, stiffness)
        matrices = np.asarray(list(blocks.values()), dtype=float)
        phases = np.exp(1j * (grid @ np.asarray(list(blocks)).T))
        hermitian = np.einsum("qr,rij->qij", phases, matrices)
        if not np.allclose(hermitian, hermitian.conj().transpose(0, 2, 1), rtol=0, atol=1e-12):
            raise ArithmeticError("non-Hermitian Bloch symbol")
        rows.append(np.linalg.eigvalsh(hermitian)[:, 0])
        counts[name] += 1
    families = ("kagome", "triangular", "warren", "square_diagonal", "reentrant")
    if counts != {name: 100 for name in families}:
        raise ValueError("unexpected Brillouin family sizes")
    return np.asarray(rows), {
        "source": "verge", "axis": "motif, shape and prestress", "motifs": dict(counts),
        "phase_grid": grid.tolist(),
        "source_sha256": {f: sha256((repo / "verge" / f).read_bytes())
                          for f in ("lattices.py", "symbol.py")},
    }


def packing(root):
    """Use six independent Gram entries per frame for both cell and point cloud."""
    path = root / "Projects/incentre-lattices/autoresearch-fold/best/path.npz"
    with np.load(path, allow_pickle=False) as data:
        cells, points = data["Ls"], data["Xs"]
    x = points - points.mean(axis=1, keepdims=True)
    radii = np.linalg.norm(x, axis=2)
    i, j = np.triu_indices(3)
    gram = cells @ cells.transpose(0, 2, 1)
    scatter = x.transpose(0, 2, 1) @ x / x.shape[1]
    cloud = np.column_stack([gram[:, i, j], scatter[:, i, j], np.linalg.det(cells),
                             radii.min(axis=1), radii.max(axis=1), radii.mean(axis=1)])
    return cloud, {"source": "incentre-lattices", "axis": "trajectory frame",
                   "source_sha256": sha256(path.read_bytes())}


def shuffle_matrices(engine):
    """Check the rank of each formal relation matrix and its non-Hoffman block modulo 127."""
    checks = {}
    for weight in range(2, 10):
        words = engine["indices"](weight)
        ordinary = [w for w in words if not set(w) <= {2, 3}]
        basis = [w for w in words if set(w) <= {2, 3}]
        rows = list(engine["relations"](weight))
        pivots = {}
        for row in rows:
            v = np.array([row.get(w, 0) for w in ordinary + basis], dtype=np.int64) % 127
            while v.any():
                col = int(v.nonzero()[0][0])
                if col not in pivots:
                    pivots[col] = v * pow(int(v[col]), -1, 127) % 127
                    break
                v = (v - v[col] * pivots[col]) % 127
        if set(pivots) != set(range(len(ordinary))) or len(basis) != engine["dimension"](weight):
            raise ArithmeticError("unexpected shuffle rank or pivot set")
        checks[str(weight)] = {"rows": len(rows), "words": len(words), "rank_mod_127": len(pivots),
                               "hoffman": len(basis)}
    return checks


def arithmetic(root):
    path = root / "Projects/math0-openai-tensor-schanuel/dec12_engines/mzv/mzv.py"
    mzv = runpy.run_path(str(path))
    limit = 1600
    rad, omega = [1] * (limit + 1), [0] * (limit + 1)
    for prime in range(2, limit + 1):
        if omega[prime] == 0:
            for k in range(prime, limit + 1, prime):
                rad[k] *= prime
                omega[k] += 1

    def valuation(number, prime):
        exponent = 0
        while number % prime == 0:
            exponent += 1
            number //= prime
        return exponent

    rows = []
    for c in range(3, limit + 1):
        for a in range(1, (c + 1) // 2):
            b = c - a
            if math.gcd(a, b) != 1:
                continue
            log_r = math.log(rad[a] * rad[b] * rad[c])
            quality = math.log(c) / log_r
            if quality < 0.78:
                continue
            factors = (omega[a], omega[b], omega[c])
            v2, v3, v5, v7 = (valuation(a * b * c, p) for p in (2, 3, 5, 7))
            rows.append([math.log(a), math.log(b), math.log(c), math.log(rad[a]),
                         math.log(rad[b]), math.log(rad[c]), quality, math.log(c) - log_r,
                         *factors, v2, v3, v5 + v7, (b - a) / c,
                         math.log1p(mzv["dimension"](sum(factors)))])
    rows.sort(key=lambda r: (r[2], r[6]))
    return np.array(rows), {"source": "math0", "axis": "log c then quality", "max_c": limit,
                            "min_quality": 0.78, "mzv_sha256": sha256(path.read_bytes()),
                            "shuffle_matrices": shuffle_matrices(mzv)}


def pitches(root):
    path = root / "Projects/hist0ria/excavations/jing-fang-table/jing_fang_table.json"
    table = json.loads(path.read_bytes())
    rows, disagreements = [], 0
    directions = Counter()
    for record in table["rows"]:
        n = record["number"]
        a, b, c = record["pipe"]
        p, q, r = record["string"]
        # Compare dimensionless digits: pipe divided by one cun and
        # string by one chi. The last numerator is in tenths of a chi.
        pipe, string = a + b / 10 + c / 100, p + q / 10 + r / (10 * 19683)
        disagreements += (10 * p + q) * 19683 + r != 10 * n
        direction = record["direction"]
        directions[direction] += 1
        octave = math.log2(177147 / n)
        rows.append([math.log(n), octave, record["days"], pipe, string, pipe - string,
                     math.log1p(r), {"down": -1, "up": 1}[direction],
                     math.cos(math.tau * octave), math.sin(math.tau * octave)])
    return np.array(rows), {"source": "Jing Fang", "axis": "transcribed pitch table order",
                            "directions": dict(directions), "string_disagreements": disagreements,
                            "source_sha256": sha256(path.read_bytes())}


def load(root: Path):
    """Reject truncated inputs instead of silently changing the Holm family."""
    streams = (
        ("D1", connectome, (512, 16)), ("D2", exoplanets, (2421, 14)),
        ("D3", heritage, (384, 16)), ("D4a", activations, (384, 32)),
        ("D4b", diagnostics, (90, 6)), ("D5", brillouin, (500, 16)),
        ("D5b", packing, (793, 16)), ("D6", arithmetic, (331, 16)), ("D7", pitches, (60, 10)),
    )
    for name, extract, expected in streams:
        cloud, meta = extract(root)
        x = np.asarray(cloud, dtype="<f8", order="C")
        if x.shape != expected or not np.isfinite(x).all():
            raise ValueError(f"{name}: expected finite {expected} array, obtained {x.shape}")
        yield name, x, {**meta, "shape": list(x.shape), "sha256": sha256(x.tobytes())}
