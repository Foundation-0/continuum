"""Local CPU replay. The offline suite uses only Python's standard library."""
import argparse
import ctypes as ct
from fractions import Fraction
import json
import math
import os
from pathlib import Path
import statistics
import sys
import time

os.environ.update(CUDA_VISIBLE_DEVICES="", OPENBLAS_NUM_THREADS="1",
                  OMP_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import numpy as np
from analysis_rules import best, classify, compare, frontier
from inputs_lock import LockError, require_inputs, verify_stream

LIB = ct.CDLL(str(ROOT / "build/libwave.so"))
LIB.cw_rank_bound.restype = ct.c_double
T = 6
RIDGE = 1e-3
DRAWS = 512


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def peak():
    line = next(line for line in Path("/proc/self/status").read_text().splitlines()
                if line.startswith("VmHWM:"))
    value = int(line.split()[1])
    require(0 < value < 1048576, f"VmHWM {value} kB out of bounds")
    return value


def ptr(array):
    require(array.flags.c_contiguous and array.dtype in
            (np.float64, np.int64, np.uint64), "incorrect C array layout")
    return ct.c_void_p(array.ctypes.data)


def call(function, *args):
    code = function(*(ptr(x) if isinstance(x, np.ndarray) else x for x in args))
    require(code == 0, f"{function.__name__} failed ({code})")


def standardize(raw):
    sd = raw.std(axis=0)
    return np.ascontiguousarray((raw-raw.mean(axis=0))/np.where(sd > 1e-12, sd, 1.))


def sample(x, cap):
    return x[np.linspace(0, len(x)-1, min(cap, len(x)), dtype=int)]


def caelis(x):
    n, d = x.shape
    s, e, info = np.empty((d, d)), np.empty(d+1), np.empty(4)
    call(LIB.cw_caelis, ct.c_size_t(n), d, x, ct.c_double(1e-8), ct.c_double(.5),
         s, e, info)
    return s, e, info


def timed(fn):
    fn()
    times = []
    for _ in range(7):
        start = time.perf_counter_ns()
        for _ in range(10):
            result = fn()
        times.append((time.perf_counter_ns()-start)/10000)
    return result, statistics.median(times)


def geometry(x):
    n, d = x.shape
    s, e, (pr, error, dtn, gauge) = caelis(x)
    eye = np.eye(d)
    h = s + RIDGE*eye
    w = np.empty_like(s)
    args = d, ptr(s), ct.c_double(RIDGE), ptr(w)

    def z10():
        require(LIB.cw_z10(*args) == 0, "Z10 failed")
        return w

    def eigen():
        values, axes = np.linalg.eigh(h)
        return (axes/np.sqrt(values)) @ axes.T

    def schulz():
        scale = np.linalg.norm(h, np.inf)
        y, z = h/scale, eye
        for _ in range(32):
            residual = eye-z@y
            if np.linalg.norm(residual) <= 1e-13:
                return z/np.sqrt(scale)
            step = eye+0.5*residual
            y, z = y@step, step@z
        raise ArithmeticError("Newton-Schulz did not converge")

    ref, eigen_us = timed(eigen)
    newton, ns_us = timed(schulz)
    w, z_us = timed(z10)
    rel = float(np.linalg.norm(w-ref)/np.linalg.norm(ref))
    require(error < 1e-11 and rel <= 1e-12, "resolvent or whitening accuracy")
    radial = x / np.sqrt((x*x).sum(axis=1, keepdims=True)+1e-16)
    after = caelis(radial@w)[2][0]
    spd = [a.T@a/len(a)+.01*eye for a in np.split(x, [n//3, 2*(n//3)])]
    m = np.empty(9)
    call(LIB.cw_cat, d, *spd, m)
    require(m[5] < 1e-10 and m[6] >= -1e-10 and m[7] < 1e-10 and m[8] >= -1e-10,
            "CAT midpoint, chord or tail discrepancy")
    cat = dict(zip(("gain", "loss", "volume_change", "cancellation", "distance",
                    "tail_error", "excess", "midpoint_drift", "inflation"), m, strict=True))
    if not math.isfinite(m[3]):
        cat["cancellation"] = None
    return {"PR_d": pr, "PR_d_after": after, "prewhitened": bool(gauge),
            "dtn": dtn, "thomson_error": error, "e": e.tolist(),
            "z10_error": rel, "ns_error": np.linalg.norm(newton-ref)/np.linalg.norm(ref),
            "z10_us": z_us, "eigh_us": eigen_us, "ns_us": ns_us,
            "speedup_vs_eigh": eigen_us/z_us, "speedup_vs_ns": ns_us/z_us}, cat


def resolvent(n, k, hollow=True):
    # Periodize the geometric Green function of the nearest-neighbor walk.
    q = T/(T+k)
    rho = q/(1+math.sqrt(1-q*q))
    i = np.arange(n)
    distance = abs(i[:, None]-i)
    g = rho**distance + rho**(n-distance)
    if hollow:
        np.fill_diagonal(g, 0)
    return g/g[0].sum()


def smooth(x, g):
    n, d = x.shape
    output = [np.empty_like(x) for _ in range(3)]
    call(LIB.cw_smooth, n, d, x, g, *output)
    return dict(zip(("HC", "quadratic", "linear"), output))


def dist2(x, y):
    return np.mean(np.abs(x-y).sum(axis=1)**2)


def cesaro(x):
    return sum(math.comb(t, j)*dist2(x, np.roll(x, 2*j-t, axis=0))/(1 << t)
               for t in range(1, T+1) for j in range(t+1))/T


def cotype(x, y, denom, anchor=1):
    return (anchor*dist2(x, y) + T*dist2(y, np.roll(y, 1, axis=0)))/denom


def polygon(x, g):
    # Paired real and imaginary coordinates, processed in blocks of two pairs.
    frame = np.exp(1j*np.arange(20)*np.pi/20)
    u = x[:, ::2] + 1j*x[:, 1::2]
    y = np.empty_like(u)
    for j in range(0, u.shape[1], 2):
        projected = (u[:, j:j+2, None]*frame.conj()).real.copy()
        smoothed = smooth(projected.reshape(len(x), -1), g)["quadratic"]
        y[:, j:j+2] = 2*(smoothed.reshape(projected.shape)@frame)/len(frame)
    return {"M": 20, "relative_l1": np.abs(u-y).sum()/np.abs(u).sum(),
            "cotype": cotype(u, y, cesaro(u))}


def markov(x, seed, rope):
    rng = np.random.default_rng(seed)
    spikes = rng.random(x.shape) < .05
    contaminated = x + spikes*rng.choice([-8., 8.], size=x.shape)*x.std(axis=0)
    denom = cesaro(x)
    metrics = {"rows": len(x), "spikes": int(spikes.sum())}
    for k in (1, 2):
        g = resolvent(len(x), k)
        result = {"p": k/(T+k)}
        for label, data in (("clean", x), ("spiked", contaminated)):
            outputs = smooth(data, g)
            outputs["euclidean"] = np.broadcast_to(data.mean(axis=0), x.shape)
            linear = np.abs(x-outputs["linear"]).sum()
            result[label] = {
                name: {"error": np.abs(x-y).sum()/np.abs(x).sum(),
                       "gain": 1-np.abs(x-y).sum()/linear, "cotype": cotype(x, y, denom)}
                for name, y in outputs.items()}
        full = resolvent(len(x), k, hollow=False)
        y = smooth(x, full)["HC" if k == 1 else "quadratic"]
        result["full_cotype"] = cotype(x, y, denom)
        require(result["full_cotype"] <= (3024 if k == 1 else 32), "full cotype bound")
        if k == 2:
            result["six_anchor_cotype"] = cotype(x, y, denom, anchor=6)
            require(result["six_anchor_cotype"] <= 32, "strengthened cotype bound")
            result["geometric_over_cesaro"] = sum(
                w*dist2(x, np.roll(x, i, axis=0)) for i, w in enumerate(full[0]))/denom
            require(result["geometric_over_cesaro"] <= 2+1e-12, "geometric bound")
            if rope:
                result["complex_full"] = polygon(x, full)
                require(result["complex_full"]["cotype"] <= 52, "complex cotype bound")
        metrics[f"p{k}"] = result
    return metrics


def scalar_baselines(y, energy):
    n, d = y.shape
    peak_value = int(abs(y).max())
    uniform, svd = [], []
    for k in range(2, 11):
        levels = (1 << (k-1))-1
        a = y*levels
        code = np.sign(a)*((abs(a)+peak_value//2)//peak_value)
        residual = (a-code*peak_value).ravel()
        loss = Fraction(sum(int(z)**2 for z in residual), energy*levels**2)
        uniform.append([32 + k*y.size, float(loss)])
    u, singular, v = np.linalg.svd(y, full_matrices=False)
    left = (u*singular).astype(np.float32).astype(float)
    right = v.astype(np.float32).astype(float)
    for rank in range(1, d+1):
        loss = np.sum((y-left[:, :rank]@right[:rank])**2)/energy
        svd.append([32+32*rank*(n+d), loss])
    rank95 = int(np.searchsorted(np.cumsum(singular**2), .95*energy)+1)
    return uniform, svd, rank95


def codec(y):
    n, d = y.shape
    energy = int(np.sum(y*y))
    uniform, svd, rank95 = scalar_baselines(y, energy)
    plain, wraps = [], []
    for rank in sorted({0, 1, 2, 4, min(8, d), d}):
        for b in (2, 3, 4, 6, 8):
            for q in (1, 2, 3, 4):
                stats = np.empty(4, dtype=np.uint64)
                call(LIB.cw_fit, n, d, rank, 8, b, q, y, stats)
                sse0, sse, count, extra = map(int, stats)
                bits = 32 + (n+d)*rank*(1+(q+b+1)//2)
                point = {"r": rank, "b": b, "q": q, "bits": bits,
                         "sse": sse0, "count": 0}
                plain.append(point)
                wrapped = dict(point, bits=bits+extra, sse=sse, count=count)
                if count:
                    wraps.append(wrapped)
                if (rank, b, q) == (2, 3, 2):
                    fixed, baseline = wrapped, point
    # Compare integer squared residuals at exactly the same maximum payload.
    # Both the header and every wrap position are charged before admission.
    accepted = [w for w in wraps if w["sse"] < best(plain, w["bits"])["sse"]]
    adaptive = frontier(plain+accepted)
    budget = fixed["bits"]
    at_budget = best(adaptive, budget)
    plain_at_budget = best(plain, budget)
    # Below two bits, include a zero reconstruction and a one-bit sign
    # code with mean absolute amplitude (the header stores its numerator).
    magnitude = int(abs(y).sum())
    require(magnitude.bit_length() <= 32, "sign scale storage")
    sign = [32+y.size, float(1-Fraction(magnitude**2, y.size*energy))]
    def feasible(points):
        return min(([32, 1.0], *(p for p in points if p[0] <= budget)),
                   key=lambda p: p[1])
    ref = feasible([sign]+uniform)
    mse = fixed["sse"]/energy
    bound = (LIB.cw_rank_bound(rank95, 3, 2, ct.c_double(mse)) if mse < 1 else None)
    return {"rows": n, "f": 8, "energy": energy, "rank95": rank95,
            "fixed": {**fixed, "mse": mse, "plain_mse": baseline["sse"]/energy,
                      "plain_budget_mse": plain_at_budget["sse"]/energy,
                      "overhead": budget-baseline["bits"], "uniform_budget": ref,
                      "svd_budget": feasible(svd),
                      "beats_plain_budget": fixed["sse"] < plain_at_budget["sse"],
                      "beats_uniform": mse < ref[1], "rank95_proxy": bound},
            "adaptive_at_fixed_budget": {**at_budget, "mse": at_budget["sse"]/energy},
            "wrap_candidates": len(wraps), "wrap_admissions": len(accepted),
            "plain": frontier(plain), "adaptive": adaptive,
            "uniform": [sign]+uniform, "svd32": svd}


def spectrum(x):
    quant = np.rint(np.clip(x, -4, 4)*4).astype(np.int64, order="C")
    gram, coeff, stats = np.empty(16, np.int64), np.empty(4, np.int64), np.empty(4)
    call(LIB.wave_spectrum, quant, *quant.shape, 3, gram, coeff, stats)
    require(0 <= stats[0] <= stats[1]+1e-12, "spectral lower bound")
    return {"coeff": coeff.tolist(), "lower": stats[0], "minimum_grid": stats[1],
            "maximum_grid": stats[2], "coherence": stats[3]}


def nulls(x, seq, y, seed):
    core = np.empty((DRAWS+1, 4))
    aux = np.empty_like(core)
    n, d = x.shape
    panel = sample(seq, 64)
    h = len(panel)
    start = time.perf_counter()
    call(LIB.cw_nulls, n, d, x, DRAWS, ct.c_uint64(seed), core)
    elapsed = time.perf_counter()-start
    start = time.perf_counter()
    call(LIB.cw_aux, n, d, x, h, panel, resolvent(h, 1), resolvent(h, 2),
         len(y), y, DRAWS, ct.c_uint64(seed+1), aux)
    extra = time.perf_counter()-start
    tests = {"anisotropy": compare(core[:, 0]), "spectrum": compare(core[:, 1]),
             "axis_sparsity": compare(core[:, 2]), "CAT": compare(aux[:, 0]),
             "HC": compare(aux[:, 1], True), "quadratic": compare(aux[:, 2], True),
             "paired": compare(aux[:, 1]-aux[:, 2]),
             "wrap": compare(aux[:, 3], True)}
    for k, name in ((1, "HC"), (2, "quadratic")):
        output = smooth(panel, resolvent(h, k))[name]
        loss = np.abs(panel-output).sum()/np.abs(panel).sum()
        require(abs(loss-tests[name]["value"]) < 1e-11, "panel null statistic")
    return tests, {"seed": seed, "smoother_panel": h, "haar_drift": max(core[:, 3]),
                   "core_seconds": elapsed, "aux_seconds": extra}


def analyze(name, raw, meta, seed):
    x = standardize(raw)
    seq = standardize(sample(raw, 512))
    part = sample(seq, 128)
    y = np.rint(part*256/np.sqrt(np.mean(part*part))).astype(np.int64)
    geo, cat = geometry(x)
    spectra = spectrum(x)
    if name == "D5":
        # Transpose the Bloch samples, retaining all five hundred surfaces
        # as separate traces summed in the same phase order.
        phase = standardize(raw.T)
        coeff = sum(np.array(spectrum(phase[:, j:j+50])["coeff"], dtype=np.int64)
                    for j in range(0, phase.shape[1], 50))
        traces = np.rint(np.clip(phase, -4, 4)*4).astype(np.int64)
        gram = np.fromfunction(lambda i, j: np.abs(i-j), (4, 4), dtype=int)
        moments = coeff//np.arange(4, 0, -1)
        call_gram = np.ascontiguousarray(moments[gram])
        require(LIB.wave_ldl(ptr(call_gram), 4) == 1 and
                int((traces**2).sum()) == moments[0], "phase Gram")
        spectra["phase_coeff"] = coeff.tolist()
        low, high = 0, int(moments[0])
        while low < high:
            mid = (low+high+1)//2
            shifted = call_gram-mid*np.eye(4, dtype=np.int64)
            status = LIB.wave_ldl(ptr(shifted), 4)
            require(status in (0, 1), "phase margin overflow")
            if status:
                low = mid
            else:
                high = mid-1
        spectra["phase_lower"] = low/int(moments[0])
    coding = codec(y)
    smoothing = markov(seq, seed, name == "D4a")
    tests, timing = nulls(x, seq, y, seed)
    for key, ref in (("anisotropy", 1-geo["PR_d"]), ("spectrum", spectra["coherence"]),
                     ("CAT", cat["distance"]), ("wrap", coding["fixed"]["mse"])):
        require(abs(tests[key]["value"]-ref) < 1e-9, f"null statistic mismatch {key}")
    require(timing["haar_drift"] < 1e-11, "Haar drift")
    # Twelve section means of four interleaved channel groups. Only summaries
    # and scores are exported, with no individual rows or model parameters.
    fixture = [[int(round(256*chunk[:, j::4].mean())) for j in range(4)]
               for chunk in np.array_split(x, 12)]
    compact = np.array(fixture, dtype=float)/256
    check = {"sections": fixture, "pr": caelis(compact)[2][0],
             "coeff": spectrum(compact)["coeff"]}
    return {"id": name, "metadata": meta, "geometry": geo, "CAT": cat,
            "markov": smoothing, "codec": coding, "spectrum": spectra, "tests": tests,
            "nulls": timing, "peak_kb": peak()}, check


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=os.environ.get("CONTINUUM_DATA_ROOT"))
    parser.add_argument("--output", type=Path, default=ROOT / "build/replay")
    parser.add_argument("--unlocked", action="store_true",
                        help="skip inputs.lock.json; the output is then NOT a replay of RESULTS.md")
    args = parser.parse_args()
    if not args.root:
        parser.error("supply --root or CONTINUUM_DATA_ROOT")
    if args.unlocked:
        lock = None
        print("WARNING: --unlocked: inputs are not checked against inputs.lock.json, "
              "so these results do not reproduce RESULTS.md", file=sys.stderr, flush=True)
    else:
        # Check every input before any of them is read or imported.
        lock = require_inputs(args.root, os.environ.get("CONTINUUM_MODEL_DIR"))
    from clouds import load
    start = time.perf_counter()
    rows, fixtures = [], {}
    for index, (key, x, meta) in enumerate(load(args.root)):
        if lock is not None:
            verify_stream(lock, key, meta)
        row, fixtures[key] = analyze(key, x, meta, 17417+17*index)
        rows.append(row)
        print(key, row["peak_kb"], "kB", row["nulls"], flush=True)
    counts = classify(rows)
    result = {"draws": DRAWS, "t": T, "wins": counts, "rows": rows,
              "input_lock": "bypassed" if lock is None else "verified",
              "elapsed_seconds": time.perf_counter()-start, "peak_kb": peak()}
    args.output.mkdir(parents=True, exist_ok=True)
    for key, value in (("results", result), ("sections", fixtures)):
        path = args.output / (key+".json")
        path.write_text(json.dumps(value, ensure_ascii=False, sort_keys=True,
                                   allow_nan=False, separators=(",", ":"))+"\n")
    print(counts, result["elapsed_seconds"], "seconds", peak(), "kB")


if __name__ == "__main__":
    try:
        main()
    except LockError as error:
        sys.exit(f"FAIL {error}")
