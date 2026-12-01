#!/usr/bin/env python3
"""Must-fail controls for the two instruments and a re-derivation of the committed verdict.

Standard library only, no bare `assert`, silent on success (exit 0), one `FAIL ...` line and
exit 1 otherwise.  Runs identically under `python3 -I -B`, `-I -O -B` and `-I -B -W error`.
"""
import json
import os
import sys
import tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "instrument"))
import morphology as M  # noqa: E402
import surface as S  # noqa: E402

FAILURES = []


def check(cond, label):
    if not cond:
        FAILURES.append(label)


def write_export(lines):
    fd, path = tempfile.mkstemp(suffix=".jsonl")
    with os.fdopen(fd, "w", encoding="utf-8") as fh:
        for rec in lines:
            fh.write(json.dumps(rec) + "\n")
    return path


def synthetic_export(truncate=False, unknown=False):
    """Hand-written export: a prelude with Eq/HAdd/Nat/OfNat and one unit module `U`."""
    names = [
        (0, "Eq", "idd", "Init.Prelude"),
        (1, "HAdd.hAdd", "iiicdd", "Init.Prelude"),
        (2, "Nat", "", "Init.Prelude"),
        (3, "instHAdd", "ic", "Init.Prelude"),
        (4, "instAddNat", "", "Init.Prelude"),
        (5, "OfNat.ofNat", "idc", "Init.Prelude"),
        (6, "instOfNatNat", "d", "Init.Prelude"),
        (7, "U.f", "dd", "U"),
        (8, "U.g", "dd", "U"),
        (9, "U.comm_f", "dd", "U"),
        (10, "U.comm_g", "dd", "U"),
        (11, "U.assoc_like", "ddd", "U"),
        (12, "U.closed", "", "U"),
        (13, "U.add_two", "d", "U"),
        (14, "U.add_three", "d", "U"),
        (15, "U._private_aux", "d", "U"),
        (16, "U", "", ""),
    ]
    nat = "(C 2)"

    def comm(c):
        return f"(P d {nat} (P d {nat} (A (C 0 (s 0)) {nat} (A (C {c}) #1 #0) (A (C {c}) #0 #1))))"

    def plus(a, b):
        return f"(A (C 1 0 0 0) {nat} {nat} {nat} (A (C 3 0) {nat} (C 4)) {a} {b})"

    def lit(n):
        return f"(A (C 5 0) {nat} (N {n}) (A (C 6) (N {n})))"

    def add_const(n):
        return f"(P d {nat} (A (C 0 (s 0)) {nat} {plus('#0', lit(n))} {plus(lit(n), '#0')}))"

    consts = [
        (9, comm(7)), (10, comm(8)),
        (11, f"(P d {nat} (P d {nat} (P d {nat} (A (C 0 (s 0)) {nat} (A (C 7) (A (C 7) #2 #1) #0) "
             f"(A (C 7) #2 (A (C 7) #1 #0))))))"),
        (12, f"(A (C 0 (s 0)) {nat} (A (C 7) {lit(3)} {lit(4)}) {lit(7)})"),
        (13, add_const(2)), (14, add_const(3)), (15, comm(7)),
    ]
    lines = [{"r": "const", "id": cid, "k": "thm", "mod": 16, "nlp": 0, "t": t, "vd": [], "ax": []}
             for cid, t in consts]
    lines += [{"r": "name", "id": i, "n": n, "k": "thm", "sig": sig, "mod": mod, "internal": False}
              for i, n, sig, mod in names]
    if unknown:
        lines.append({"r": "mystery"})
    if not truncate:
        lines.append({"r": "end", "count": len(consts)})
    return write_export(lines)


def forms(path):
    dump = M.Dump(path)
    out = {}
    for rec in dump.consts:
        name = dump.name(rec["id"])
        v = M.view(M.parse_sexpr(rec["t"]), dump, "unit", frozenset(["U"]))
        out[name] = (v, M.canon(v, M.n2_label), M.canon(v, M.n1_label))
    return out


def test_kernel_forms():
    path = synthetic_export()
    try:
        f = forms(path)
    finally:
        os.remove(path)
    check(f["U.comm_f"][1] == f["U.comm_g"][1], "N2 must ignore which unit constant is named")
    check(f["U.comm_f"][1] != f["U.assoc_like"][1], "N2 must separate commutativity from associativity")
    check("c0" in f["U.comm_f"][1] and "U.f" not in f["U.comm_f"][1], "N2 must not leak unit names")
    check("Nat" in f["U.comm_f"][2] and "Nat" not in f["U.comm_f"][1], "N1 keeps prelude names, N2 does not")
    check("instHAdd" not in f["U.add_two"][2], "instance arguments must be erased")
    check(f["U.add_two"][1] == f["U.add_three"][1], "N2 must abstract literal values")
    check(f["U.add_two"][2] != f["U.add_three"][2], "N1 must keep literal values")
    check(M.has_bvar(f["U.comm_f"][0]) and not M.has_bvar(f["U.closed"][0]), "closed statements are not quantified")
    check(not M.in_population("U._private_aux") and M.in_population("U.comm_f"), "population rule")
    check(not M.in_population("T.mk.injEq") and not M.in_population("T.brecOn.eq")
          and not M.in_population("f.eq_1"), "auto-generated theorems are outside the population")


def test_fail_closed_loading():
    for kwargs, label in (({"truncate": True}, "truncated export"), ({"unknown": True}, "unknown record")):
        path = synthetic_export(**kwargs)
        try:
            M.Dump(path)
            check(False, f"{label} must be refused")
        except M.RefusedInput:
            pass
        finally:
            os.remove(path)
    for bad in ("(A (C 1)", "(A))", ""):
        try:
            M.parse_sexpr(bad)
            check(False, f"unbalanced S-expression {bad!r} must be refused")
        except M.RefusedInput:
            pass


def test_recurrence_and_motifs():
    items = [("u1", "a"), ("u2", "a"), ("u1", "b"), ("u1", "b"), ("u2", "c"), ("u3", "d"), ("u1", "d")]
    r, hits, total = M.recurrence(items)
    check((r, hits, total) == (Fraction(4, 7), 4, 7), "recurrence counts forms seen in two units")
    r2, _, _ = M.recurrence(items, exclude=frozenset(["a"]))
    check(r2 == Fraction(2, 7), "excluded (control) forms must not count")
    check(M.recurrence([("u1", "b"), ("u1", "b")])[0] == 0, "repeats inside one unit are not recurrence")
    mean, per = M.motif_sharing({"u1": {1, 2, 3, 4}, "u2": {3, 4, 5, 6}, "u3": {9}}, exclude=frozenset([4]),
                                min_motifs=2)
    check(per == {"u1": Fraction(1, 4), "u2": Fraction(1, 4)} and mean == Fraction(1, 4),
          "motif sharing honours exclusion and the unit-size floor")
    check(M.p_value(Fraction(1, 2), [Fraction(0)] * 99) == Fraction(1, 100), "smallest p-value is 1/(n+1)")
    check(M.p_value(Fraction(0), [Fraction(0)] * 99) == Fraction(1), "ties count against the observation")


def test_surrogates_preserve_what_they_claim():
    path = synthetic_export()
    try:
        f = forms(path)
    finally:
        os.remove(path)
    views = [f[n][0] for n in ("U.comm_f", "U.assoc_like", "U.add_two")]
    rng = M.make_rng("test/4B")
    sur = M.surrogate_4b(views, rng)
    for a, b in zip(views, sur):
        ha, la = M.slots(a)
        hb, lb = M.slots(b)
        check(sorted(map(repr, ha)) == sorted(map(repr, hb)) and sorted(map(repr, la)) == sorted(map(repr, lb)),
              "4B must keep each statement's label multiset")
        check(M.size(a) == M.size(b), "4B must keep each statement's skeleton size")
    sur_a = M.surrogate_4a(views, M.make_rng("test/4A"))
    pooled = lambda vs: sorted(repr(x) for v in vs for part in M.slots(v) for x in part)  # noqa: E731
    check(pooled(views) == pooled(sur_a), "4A must keep the pooled label multiset")
    check([M.size(v) for v in views] == [M.size(v) for v in sur_a], "4A must keep every skeleton size")
    check(M.make_rng("x").random() == M.make_rng("x").random() and
          M.make_rng("x").random() != M.make_rng("y").random(), "surrogate seeds are deterministic")
    try:
        M.rebuild(views[0], [], [])
        check(False, "rebuild with too few labels must be refused")
    except (StopIteration, RuntimeError, M.RefusedInput):
        pass


def test_surface():
    src = (
        "/- block /- nested -/ comment theorem fake : 1 = 1 := rfl -/\n"
        "theorem comm_f (a b : T) : f a b = f b a := by simp -- theorem ghost : 0 = 0 := rfl\n"
        "theorem comm_g (x y : Q) : g x y = g y x := by simp\n"
        "theorem closed : f 3 4 = 7 := by decide\n"
        "theorem assoc (a b c : T) : f (f a b) c = f a (f b c) := by simp\n"
    )
    st = {n: s for n, s in S.statements(src)}
    check(set(st) == {"comm_f", "comm_g", "closed", "assoc"}, "comments must not yield theorems")
    sch = {n: S.schema(S.tokens(s)) for n, s in st.items()}
    check(sch["comm_f"] == sch["comm_g"], "surface schema must ignore names")
    check(sch["comm_f"] != sch["assoc"], "surface schema must separate different shapes")
    check(S.has_binder(S.tokens(st["comm_f"])) and not S.has_binder(S.tokens(st["closed"])),
          "surface quantified rule")
    r, hits, total = S.recurrence([("u1", "a"), ("u2", "a"), ("u2", "b")], exclude=frozenset())
    check((hits, total) == (2, 3), "surface recurrence")


def test_committed_verdict_is_rederived():
    """R7: the verdict in results.json must follow from the numbers beside it."""
    path = os.path.join(HERE, "results.json")
    if not os.path.exists(path):
        check(False, "results.json is missing")
        return
    with open(path, encoding="utf-8") as fh:
        res = json.load(fh)
    floor, floor_n1, alpha, ceil, margin = (Fraction(1, 10), Fraction(1, 20), Fraction(1, 40),
                                            Fraction(1, 20), Fraction(1, 20))

    def nulls_ok(block, observed):
        ok = True
        for n in block["nulls"].values():
            p, mean = Fraction(n["p"]), Fraction(n["mean"])
            flags = (p <= alpha, mean <= ceil, observed - mean >= margin)
            check(flags == (n["pass_p"], n["pass_ceiling"], n["pass_margin"]), "null flags must match their numbers")
            ok = ok and all(flags)
        return ok

    passes = {}
    for name in ("D", "H"):
        h1, h2 = res["sets"][name]["H1"], res["sets"][name]["H2"]
        r = Fraction(h1["R_spec"])
        check(r == Fraction(h1["hits"], h1["population"]), "R_spec must equal hits/population")
        p1 = (r >= floor and Fraction(h1["R_spec_N1"]) >= floor_n1 and Fraction(h1["R_spec_S"]) >= floor
              and nulls_ok(h1, r))
        m = Fraction(h2["M_spec"])
        p2 = m >= floor and nulls_ok(h2, m)
        check(p1 == h1["pass"] and p2 == h2["pass"], f"pass flags of set {name} must match their numbers")
        passes[name] = (p1, p2)
    h1_all, h2_all = all(p[0] for p in passes.values()), all(p[1] for p in passes.values())
    any_pass = any(x for p in passes.values() for x in p)
    sensitive = (Fraction(res["control"]["positive_control_K"]) >= floor
                 and Fraction(res["control"]["positive_control_S"]) >= floor)
    expected = ("INSTRUMENT_INSENSITIVE" if not sensitive else
                "PHASE1_PASS" if h1_all and h2_all else "PHASE1_PARTIAL" if any_pass else "NOT_SHOWN")
    check(res["verdict"]["overall"] == expected, "overall verdict must follow from the numbers")
    check((res["verdict"]["H1"], res["verdict"]["H2"]) == (h1_all, h2_all), "H1/H2 verdicts must follow")


def main():
    for test in (test_kernel_forms, test_fail_closed_loading, test_recurrence_and_motifs,
                 test_surrogates_preserve_what_they_claim, test_surface,
                 test_committed_verdict_is_rederived):
        test()
    if FAILURES:
        for f in FAILURES:
            sys.stderr.write(f"FAIL {f}\n")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
