#!/usr/bin/env python3
"""Exploratory analyses of the lean-corpus-morphology study (PREREGISTRATION.md section 9).

Nothing computed here counts toward the pre-registered verdict.

Usage:
  explore.py WORKDIR OUT.json
"""
import hashlib
import json
import os
import sys
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import morphology as M  # noqa: E402

INFIX = {"HAdd.hAdd": "+", "HSub.hSub": "-", "HMul.hMul": "*", "HDiv.hDiv": "/", "HMod.hMod": "%",
         "HPow.hPow": "^", "LE.le": "≤", "LT.lt": "<", "GE.ge": "≥", "GT.gt": ">", "Eq": "=",
         "Ne": "≠", "And": "∧", "Or": "∨", "Iff": "↔", "BEq.beq": "==", "bne": "!=",
         "Dvd.dvd": "∣", "and": "&&", "or": "||", "HAppend.hAppend": "++"}
LEDGER_DECLARED = {
    "formal-claims-audit/packages/boltzmann-lumpability-metashield": 212,
    "continuum/packages/kahler-schur-ptkrein": 266,
    "continuum/packages/pi-packing-covering-dichotomy": 203,
    "continuum/packages/schur-steklov-galois": 230,
    "math0/packages/strassen-spectrum-dsi": 292,
}
ALLOWED_AXIOMS = {"propext", "Quot.sound"}


def sha(s):
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


# --- readable rendering of a view (for the human reader only) ----------------------------------

def short(key):
    return key.split(M.UNIT_SEP, 1)[1] if M.UNIT_SEP in key else key


def uses_var(v, idx):
    t = v[0]
    if t == "v":
        return v[1] == idx
    if t in ("c", "lit", "sort"):
        return False
    if t == "app":
        return any(uses_var(x, idx) for x in v[1:])
    if t in ("pi", "lam"):
        return uses_var(v[1], idx) or uses_var(v[2], idx + 1)
    if t == "let":
        return uses_var(v[1], idx) or uses_var(v[2], idx) or uses_var(v[3], idx + 1)
    return uses_var(v[3], idx)


def pretty(v, d=0):
    t = v[0]
    if t == "v":
        return f"x{d - 1 - v[1]}" if v[1] < d else f"?{v[1] - d}"
    if t == "c":
        return short(v[1])
    if t == "lit":
        return v[1][1:] if v[1].startswith("n") else '"…"'
    if t == "sort":
        return v[1]
    if t == "app":
        h = v[1]
        if h[0] == "c" and h[1] in INFIX and len(v) == 4:
            return f"({pretty(v[2], d)} {INFIX[h[1]]} {pretty(v[3], d)})"
        if h[0] == "c" and h[1] == "Not" and len(v) == 3:
            return f"¬{pretty(v[2], d)}"
        if h[0] == "c" and h[1] == "Exists" and len(v) == 3 and v[2][0] == "lam":
            return f"(∃ x{d} : {pretty(v[2][1], d)}, {pretty(v[2][2], d + 1)})"
        return "(" + " ".join(pretty(x, d) for x in v[1:]) + ")"
    if t == "pi":
        if uses_var(v[2], 0):
            return f"(∀ x{d} : {pretty(v[1], d)}, {pretty(v[2], d + 1)})"
        return f"({pretty(v[1], d)} → {pretty(v[2], d + 1)})"
    if t == "lam":
        return f"(fun x{d} : {pretty(v[1], d)} => {pretty(v[2], d + 1)})"
    if t == "let":
        return f"(let x{d} : {pretty(v[1], d)} := {pretty(v[2], d)}; {pretty(v[3], d + 1)})"
    return f"{pretty(v[3], d)}.{v[2]}"


# --- content hash: identity of a declaration up to renaming ------------------------------------

class ContentHasher:
    """Merkle hash over kernel terms.  A constant of the prelude is its name; a constant the unit
    declares is the hash of its own type and body, recursively.  Two declarations from different
    units get the same hash exactly when they are the same term up to the names of the unit's
    own declarations."""

    def __init__(self, dump):
        self.dump = dump
        self.rec = {r["id"]: r for r in dump.consts}
        self.raw = {}
        self.memo = {}
        self.block_memo = {}

    def tree(self, cid, field):
        key = (cid, field)
        if key not in self.raw:
            s = self.rec[cid].get(field)
            self.raw[key] = M.parse_sexpr(s) if s is not None else None
        return self.raw[key]

    def expr(self, e, selfmap=None):
        if e is None:
            return "<over-budget>"
        if isinstance(e, str):
            return e
        tag = e[0]
        if tag == "C":
            cid = int(e[1])
            lv = " ".join(self.level(x) for x in e[2:])
            ref = selfmap[cid] if selfmap and cid in selfmap else self.const(cid)
            return f"(C {ref} {lv})"
        if tag == "A":
            return "(A " + " ".join(self.expr(x, selfmap) for x in e[1:]) + ")"
        if tag in ("L", "P"):
            return f"({tag} {self.expr(e[2], selfmap)} {self.expr(e[3], selfmap)})"
        if tag == "Z":
            return "(Z " + " ".join(self.expr(x, selfmap) for x in e[1:]) + ")"
        if tag == "S":
            return f"(S {self.level(e[1])})"
        if tag == "N":
            return f"(N {e[1]})"
        if tag == "T":
            return "(T " + sha(self.dump.strs.get(int(e[1]), ""))[:16] + ")"
        if tag == "J":
            cid = int(e[1])
            ref = selfmap[cid] if selfmap and cid in selfmap else self.const(cid)
            return f"(J {ref} {e[2]} {self.expr(e[3], selfmap)})"
        raise M.RefusedInput(f"unexpected tag {tag!r}")

    def level(self, l):
        if isinstance(l, str):
            return l
        return "(" + " ".join(self.level(x) for x in l) + ")"

    def block(self, ind_cid):
        rec = self.rec[ind_cid]
        all_ids = rec["all"]
        first = all_ids[0]
        if first in self.block_memo:
            return self.block_memo[first]
        selfmap = {}
        for i, a in enumerate(all_ids):
            selfmap[a] = f"SELF:{i}"
            for j, c in enumerate(self.rec[a]["ctors"]) if a in self.rec else []:
                selfmap[c] = f"SELFC:{i}:{j}"
        parts = []
        for a in all_ids:
            if a not in self.rec:
                parts.append("<external>" + self.dump.name(a))
                continue
            parts.append(f"I{self.rec[a]['np']}/{self.rec[a]['ni']}:" + self.expr(self.tree(a, "t"), selfmap))
            for c in self.rec[a]["ctors"]:
                parts.append("K:" + self.expr(self.tree(c, "t"), selfmap))
        h = sha("\n".join(parts))
        self.block_memo[first] = (h, all_ids)
        return self.block_memo[first]

    def const(self, cid):
        if cid in self.memo:
            return self.memo[cid]
        rec = self.rec.get(cid)
        if rec is None:
            out = "B:" + self.dump.name(cid)
        else:
            k = rec["k"]
            if k in ("thm", "axiom"):
                out = ("TH:" if k == "thm" else "AX:") + sha(self.expr(self.tree(cid, "t")))
            elif k in ("def", "opaque"):
                body = self.tree(cid, "v")
                if body is None:
                    out = "BIG:" + self.dump.name(cid)
                else:
                    out = "DF:" + sha(self.expr(self.tree(cid, "t")) + "|" + self.expr(body))
            elif k == "induct":
                h, all_ids = self.block(cid)
                out = f"IND:{h}:{all_ids.index(cid)}"
            elif k == "ctor":
                h, all_ids = self.block(rec["ind"])
                out = f"CT:{h}:{all_ids.index(rec['ind'])}:{rec['ci']}"
            elif k == "rec":
                owner = next((a for a in rec["all"] if a in self.rec), None)
                if owner is None:
                    out = "B:" + self.dump.name(cid)
                else:
                    h, all_ids = self.block(owner)
                    name = self.dump.name(cid)
                    tail = name.rsplit(".", 1)[-1]
                    idx = next((i for i, a in enumerate(all_ids)
                                if name.startswith(self.dump.name(a) + ".")), 0)
                    out = f"RC:{h}:{idx}:{tail}"
            else:
                out = "B:" + self.dump.name(cid)
        self.memo[cid] = out
        return out


def const_ids(e, acc):
    if isinstance(e, str) or e is None:
        return acc
    if e[0] == "C":
        acc.add(int(e[1]))
        return acc
    if e[0] == "J":
        acc.add(int(e[1]))
    for x in e[1:]:
        if isinstance(x, tuple):
            const_ids(x, acc)
    return acc


# --- driver ------------------------------------------------------------------------------------

def main(argv):
    work, out_path = os.path.abspath(argv[0]), argv[1]
    units = json.load(open(os.path.join(HERE, "..", "units.json")))["units"]
    log = {r["id"]: r for r in json.load(open(os.path.join(work, "build_log.json")))}

    control = M.Dump(os.path.join(work, "dump", "control_init.jsonl"))
    init_n2 = {}
    for rec in control.consts:
        name = control.name(rec["id"])
        if M.in_population(name) and rec["t"] is not None:
            v = M.view(M.parse_sexpr(rec["t"]), control)
            init_n2.setdefault(M.digest(M.canon(v, M.n2_label)), name)

    census, theorems, defs = [], [], []
    for u in units:
        rec = log[u["id"]]
        entry = {"id": u["id"], "set": u["set"], "compiled": rec["compiled"]}
        if not (rec["compiled"] and rec.get("dump", {}).get("rc") == 0):
            entry["build_error_steps"] = [s["cmd"] for s in rec["steps"] if s["rc"] != 0]
            census.append(entry)
            continue
        kinds, pop, quantified, ax_profile, bad_ax = Counter(), 0, 0, Counter(), []
        seen = set()
        for f in rec["dump"]["files"]:
            dump = M.Dump(os.path.join(work, "dump", f))
            hasher = ContentHasher(dump)
            modules = frozenset(dump.module(r["id"]) for r in dump.consts)
            unit_ids = {r["id"] for r in dump.consts}
            depth_memo = {}

            def def_depth(cid, stack=()):
                if cid in depth_memo:
                    return depth_memo[cid]
                if cid in stack:
                    return 0
                r = hasher.rec[cid]
                deps = const_ids(hasher.tree(cid, "t"), set()) | set(r.get("vd", []))
                if r["k"] == "thm":
                    deps = const_ids(hasher.tree(cid, "t"), set())
                inner = [d for d in deps if d in unit_ids and d != cid]
                depth_memo[cid] = 1 + max((def_depth(d, stack + (cid,)) for d in inner), default=-1) \
                    if inner else 0
                return depth_memo[cid]

            for r in dump.consts:
                name = dump.name(r["id"])
                key = (dump.module(r["id"]), name)
                if key in seen:
                    continue
                seen.add(key)
                kinds[r["k"]] += 1
                if r["k"] == "thm" and M.in_population(name):
                    pop += 1
                    axs = sorted(dump.name(a) for a in r.get("ax", []))
                    ax_profile[",".join(axs) or "(none)"] += 1
                    if not set(axs) <= ALLOWED_AXIOMS:
                        bad_ax.append({"name": name, "axioms": axs})
                    if r["t"] is None:
                        continue
                    v = M.view(M.parse_sexpr(r["t"]), dump, u["id"], modules)
                    q = M.has_bvar(v)
                    quantified += q
                    stmt_consts = [c for c in const_ids(hasher.tree(r["id"], "t"), set()) if c in unit_ids]
                    theorems.append({
                        "unit": u["id"], "set": u["set"], "name": name, "quantified": q,
                        "size": M.size(v), "n2": M.canon(v, M.n2_label),
                        "n1": M.canon(v, M.n1_label), "pretty": pretty(v),
                        "hash": hasher.const(r["id"]),
                        "stmt_depth": (1 + max(def_depth(c) for c in stmt_consts)) if stmt_consts else 0,
                        "proof_deps": len(r.get("vd", [])),
                    })
                elif r["k"] in ("def", "opaque") and M.in_population(name) and r.get("v") is not None:
                    body = hasher.tree(r["id"], "v")
                    v = M.view(body, dump, u["id"], modules)
                    defs.append({"unit": u["id"], "set": u["set"], "name": name, "size": M.size(v),
                                 "hash": hasher.const(r["id"]), "pretty": pretty(v)[:400]})
        entry.update({"kinds": dict(kinds), "theorems": pop, "quantified": quantified,
                      "axiom_profile": dict(ax_profile), "axioms_outside_allowed": bad_ax})
        if u["id"] in LEDGER_DECLARED:
            entry["ledger_declared"] = LEDGER_DECLARED[u["id"]]
        census.append(entry)

    # schema families
    fam = defaultdict(list)
    for t in theorems:
        if t["quantified"]:
            fam[t["n2"]].append(t)
    families = []
    for form, members in fam.items():
        us = sorted({m["unit"] for m in members})
        if len(us) < 2:
            continue
        dg = M.digest(form)
        families.append({
            "n2": form, "size": members[0]["size"], "units": us, "n_units": len(us),
            "sets": sorted({m["set"] for m in members}), "members": len(members),
            "in_init": init_n2.get(dg),
            "distinct_hashes": len({m["hash"] for m in members}),
            "distinct_n1": len({m["n1"] for m in members}),
            "examples": [{"unit": m["unit"], "name": m["name"], "pretty": m["pretty"][:600],
                          "stmt_depth": m["stmt_depth"]}
                         for m in sorted(members, key=lambda m: (m["unit"], m["name"]))[:6]],
        })
    families.sort(key=lambda f: (f["in_init"] is not None, -f["n_units"], -f["size"]))

    # unit-by-unit matrix of specific (not-in-Init) cross-unit schema matches
    pair = Counter()
    for f in families:
        if f["in_init"] is None:
            for i, a in enumerate(f["units"]):
                for b in f["units"][i + 1:]:
                    pair[(a, b)] += 1

    # recurrence by statement depth
    spec_forms = {f["n2"] for f in families if f["in_init"] is None}
    by_depth = defaultdict(lambda: [0, 0])
    for t in theorems:
        if t["quantified"]:
            d = min(t["stmt_depth"], 4)
            by_depth[(t["set"], d)][1] += 1
            by_depth[(t["set"], d)][0] += t["n2"] in spec_forms

    # verbatim-up-to-renaming declarations across units
    def groups(items, min_size):
        g = defaultdict(list)
        for x in items:
            if x["size"] >= min_size:
                g[x["hash"]].append(x)
        out = []
        for h, ms in g.items():
            us = sorted({m["unit"] for m in ms})
            if len(us) >= 2:
                out.append({"hash": h[:24], "units": us, "size": ms[0]["size"],
                            "names": sorted({m["name"] for m in ms})[:8], "pretty": ms[0]["pretty"][:400]})
        out.sort(key=lambda x: (-len(x["units"]), -x["size"]))
        return out

    result = {
        "census": census,
        "totals": {"theorems": len(theorems), "quantified": sum(t["quantified"] for t in theorems),
                   "definitions": len(defs)},
        "families": families,
        "unit_pairs": [{"a": a, "b": b, "shared_specific_schemas": n}
                       for (a, b), n in sorted(pair.items(), key=lambda kv: -kv[1])],
        "recurrence_by_statement_depth": {f"{s}:{d}": {"hits": v[0], "population": v[1]}
                                          for (s, d), v in sorted(by_depth.items())},
        "identical_definitions_across_units": groups(defs, 8),
        "identical_statements_across_units": groups(theorems, 8),
    }
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(result, fh, indent=1, sort_keys=True, ensure_ascii=False)
        fh.write("\n")
    print("families spanning >=2 units:", len(families),
          "| not in Init:", sum(1 for f in families if f["in_init"] is None))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
