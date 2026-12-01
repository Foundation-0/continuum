#!/usr/bin/env python3
"""Confirmatory analysis of the lean-corpus-morphology study (PREREGISTRATION.md sections 5-7).

Usage:
  run_study.py WORKDIR INIT_SRC OUT.json aletheia=PATH cave-expedition=PATH continuum=PATH \
      math0=PATH formal-claims-audit=PATH [--perms 99] [--jobs 4]

WORKDIR is the directory build_and_dump.py wrote (build_log.json, dump/*.jsonl).
INIT_SRC is the toolchain's `src/lean/Init` directory (control corpus for instrument S).
Every reported statistic is an exact Fraction, printed as "a/b".
"""
import json
import multiprocessing
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import morphology as M  # noqa: E402
import surface as S  # noqa: E402

FLOOR, FLOOR_N1, ALPHA, NULL_CEIL, MARGIN = Fraction(1, 10), Fraction(1, 20), Fraction(1, 40), \
    Fraction(1, 20), Fraction(1, 20)
SEED_PREFIX = "lean-corpus-morphology/v1"

_G = {}  # shared with forked workers


def frac(x):
    return f"{x.numerator}/{x.denominator}"


# --- instrument K: loading ---------------------------------------------------------------------

def load_control(path):
    """Init theorems -> (N2 digests, motif digests, [(root namespace, N2 digest)] quantified)."""
    dump = M.Dump(path)
    n2, motifs, items = set(), set(), []
    for rec in dump.consts:
        name = dump.name(rec["id"])
        if rec["k"] != "thm" or not M.in_population(name) or rec["t"] is None:
            continue
        v = M.view(M.parse_sexpr(rec["t"]), dump)
        d = M.digest(M.canon(v, M.n2_label))
        n2.add(d)
        if M.size(v) <= M.MOTIF_STATEMENT_CAP:
            motifs |= M.motifs(v, M.n2_label)
        if M.has_bvar(v):
            items.append((name.split(".")[0], d))
    return n2, motifs, items


def load_unit(unit, files, dump_dir):
    """Population theorems of one unit as dict records (views included)."""
    out, seen = [], set()
    for f in files:
        dump = M.Dump(os.path.join(dump_dir, f))
        modules = frozenset(dump.module(rec["id"]) for rec in dump.consts)
        for rec in dump.consts:
            name = dump.name(rec["id"])
            if rec["k"] != "thm" or not M.in_population(name):
                continue
            key = (dump.module(rec["id"]), name)
            if key in seen:
                continue
            seen.add(key)
            if rec["t"] is None:
                out.append({"unit": unit, "name": name, "view": None})
                continue
            v = M.view(M.parse_sexpr(rec["t"]), dump, unit, modules)
            out.append({"unit": unit, "name": name, "view": v, "size": M.size(v),
                        "quantified": M.has_bvar(v), "module": key[0],
                        "axioms": sorted(dump.name(a) for a in rec.get("ax", []))})
    return out


# --- statistics on a list of (unit, view) ------------------------------------------------------

def stat_h1(units, views):
    items = [(u, M.digest(M.canon(v, M.n2_label))) for u, v in zip(units, views)]
    return M.recurrence(items, _G["init_n2"])


def stat_h1_n1(units, views):
    """N1 companion: the cross-unit match must hold in the N1 form; the Init exclusion is the
    same N2 exclusion as in H1, so this can never exceed R_spec."""
    n2 = [M.digest(M.canon(v, M.n2_label)) for v in views]
    n1 = [M.digest(M.canon(v, M.n1_label)) for v in views]
    owners = {}
    for u, f in zip(units, n1):
        owners.setdefault(f, set()).add(u)
    hits = sum(1 for f1, f2 in zip(n1, n2) if len(owners[f1]) >= 2 and f2 not in _G["init_n2"])
    return Fraction(hits, len(views)) if views else Fraction(0), hits, len(views)


def unit_motifs(units, views):
    out = {}
    for u, v in zip(units, views):
        out.setdefault(u, set())
        if M.size(v) <= M.MOTIF_STATEMENT_CAP:
            out[u] |= M.motifs(v, M.n2_label)
    return out


def stat_h2(units, views):
    return M.motif_sharing(unit_motifs(units, views), _G["init_motifs"])


def _surrogate(task):
    stat, set_name, null, k = task
    units, views = _G["sets"][set_name]
    rng = M.make_rng(f"{SEED_PREFIX}/{stat}/{set_name}/{null}/{k}")
    sur = M.surrogate_4a(views, rng) if null == "4A" else M.surrogate_4b(views, rng)
    return (stat_h1(units, sur)[0] if stat == "H1" else stat_h2(units, sur)[0])


def null_block(pool, stat, set_name, observed, perms):
    out = {}
    for null in ("4A", "4B"):
        vals = pool.map(_surrogate, [(stat, set_name, null, k) for k in range(perms)], chunksize=1)
        mean = sum(vals, Fraction(0)) / len(vals)
        out[null] = {"n": len(vals), "mean": frac(mean), "max": frac(max(vals)),
                     "p": frac(M.p_value(observed, vals)),
                     "pass_p": M.p_value(observed, vals) <= ALPHA,
                     "pass_ceiling": mean <= NULL_CEIL, "pass_margin": observed - mean >= MARGIN}
    return out


# --- instrument S ------------------------------------------------------------------------------

def surface_items(unit_recs, roots):
    items = []
    for u in unit_recs:
        base = os.path.join(roots[u["repo"]], u["path"])
        for f in u["files"]:
            for name, quantified, dg in S.scan_file(os.path.join(base, f)):
                if quantified:
                    items.append((u["id"], dg))
    return items


def surface_control(init_src):
    forms, items = set(), []
    for dp, dn, fn in os.walk(init_src):
        dn.sort()
        for f in sorted(fn):
            if not f.endswith(".lean"):
                continue
            top = os.path.relpath(os.path.join(dp, f), init_src).split(os.sep)[0]
            for name, quantified, dg in S.scan_file(os.path.join(dp, f)):
                forms.add(dg)
                if quantified:
                    items.append((name.split(".")[0] if "." in name else top, dg))
    return forms, items


# --- driver ------------------------------------------------------------------------------------

def main(argv):
    work, init_src, out_path = os.path.abspath(argv[0]), os.path.abspath(argv[1]), argv[2]
    perms, jobs, given = 99, 4, {}
    it = iter(argv[3:])
    for a in it:
        if a == "--perms":
            perms = int(next(it))
        elif a == "--jobs":
            jobs = int(next(it))
        else:
            k, v = a.split("=", 1)
            given[k] = os.path.abspath(v)
    units = json.load(open(os.path.join(HERE, "..", "units.json")))["units"]
    roots = {u["repo"]: given[u["repo"].split("/")[1]] for u in units}
    log = {r["id"]: r for r in json.load(open(os.path.join(work, "build_log.json")))}

    init_n2, init_motifs, init_items = load_control(os.path.join(work, "dump", "control_init.jsonl"))
    _G["init_n2"], _G["init_motifs"] = init_n2, init_motifs
    pos_k = M.recurrence(init_items)
    s_init_forms, s_init_items = surface_control(init_src)
    pos_s = S.recurrence(s_init_items)
    result = {
        "registration": "PREREGISTRATION.md",
        "control": {"init_population_n2_forms": len(init_n2), "init_motifs": len(init_motifs),
                    "positive_control_K": frac(pos_k[0]), "positive_control_S": frac(pos_s[0]),
                    "positive_control_floor": frac(FLOOR),
                    "instrument_sensitive": pos_k[0] >= FLOOR and pos_s[0] >= FLOOR},
        "units": [], "sets": {},
    }

    by_set = {"D": [], "H": []}
    for u in units:
        rec = log[u["id"]]
        exported = rec["compiled"] and rec.get("dump", {}).get("rc") == 0
        entry = {"id": u["id"], "set": u["set"], "compiled": rec["compiled"], "exported": exported}
        if exported:
            thms = load_unit(u["id"], rec["dump"]["files"], os.path.join(work, "dump"))
            usable = [t for t in thms if t["view"] is not None]
            entry.update({"theorems": len(thms), "over_budget": len(thms) - len(usable),
                          "quantified": sum(1 for t in usable if t["quantified"])})
            by_set[u["set"]].extend(t for t in usable if t["quantified"])
        result["units"].append(entry)

    _G["sets"] = {name: ([t["unit"] for t in recs], [t["view"] for t in recs])
                  for name, recs in by_set.items()}
    ctx = multiprocessing.get_context("fork")
    with ctx.Pool(jobs) as pool:
        for name in ("D", "H"):
            set_units, views = _G["sets"][name]
            r, r_hits, total = stat_h1(set_units, views)
            r1, r1_hits, _ = stat_h1_n1(set_units, views)
            s_items = surface_items([u for u in units if u["set"] == name], roots)
            rs, rs_hits, rs_total = S.recurrence(s_items, s_init_forms)
            m, m_units = stat_h2(set_units, views)
            h1 = {"R_spec": frac(r), "hits": r_hits, "population": total,
                  "R_spec_N1": frac(r1), "hits_N1": r1_hits,
                  "R_spec_S": frac(rs), "hits_S": rs_hits, "population_S": rs_total,
                  "nulls": null_block(pool, "H1", name, r, perms)}
            h1["pass"] = (r >= FLOOR and r1 >= FLOOR_N1 and rs >= FLOOR and all(
                n["pass_p"] and n["pass_ceiling"] and n["pass_margin"] for n in h1["nulls"].values()))
            h2 = {"M_spec": frac(m), "units_counted": len(m_units),
                  "per_unit": {u: frac(f) for u, f in sorted(m_units.items())},
                  "nulls": null_block(pool, "H2", name, m, perms)}
            h2["pass"] = (m >= FLOOR and all(
                n["pass_p"] and n["pass_ceiling"] and n["pass_margin"] for n in h2["nulls"].values()))
            result["sets"][name] = {"units": len(set(set_units)), "quantified_theorems": total,
                                    "H1": h1, "H2": h2}

    h1_pass = all(result["sets"][n]["H1"]["pass"] for n in ("D", "H"))
    h2_pass = all(result["sets"][n]["H2"]["pass"] for n in ("D", "H"))
    any_pass = any(result["sets"][n][h]["pass"] for n in ("D", "H") for h in ("H1", "H2"))
    if not result["control"]["instrument_sensitive"]:
        verdict = "INSTRUMENT_INSENSITIVE"
    elif h1_pass and h2_pass:
        verdict = "PHASE1_PASS"
    elif any_pass:
        verdict = "PHASE1_PARTIAL"
    else:
        verdict = "NOT_SHOWN"
    result["verdict"] = {"H1": h1_pass, "H2": h2_pass, "overall": verdict,
                         "alpha_per_test": frac(ALPHA), "tests": 8, "fwer_bound": frac(ALPHA * 8)}
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(result, fh, indent=1, sort_keys=True)
        fh.write("\n")
    print(verdict)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
