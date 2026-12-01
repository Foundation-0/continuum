#!/usr/bin/env python3
"""Instrument K (analysis half): name-free morphology of kernel-level Lean statements.

Reads the JSON-lines export written by KernelDump.lean and computes, for every theorem
statement, two canonical forms that carry no author-chosen names:

  N2 "schema"       every constant outside a pinned logical core is replaced by a positional
                    placeholder (first occurrence order), every literal by `#`; implicit and
                    instance arguments are erased first.  Two statements have the same N2 form
                    exactly when one becomes the other by renaming non-logical symbols.
  N1 "typed shape"  as N2, but constants of Lean's own prelude keep their names and literals
                    keep their values; only constants declared by the unit under study are
                    replaced by positional placeholders.

Standard library only.  No floats on any decision path: statistics are exact Fractions.
"""
import hashlib
import json
import random
import sys
from collections import defaultdict
from fractions import Fraction

sys.setrecursionlimit(1_000_000)

# --- pinned constants (PREREGISTRATION.md section 4) -------------------------------------------

LOGICAL_CORE = frozenset([
    "Eq", "Ne", "HEq", "And", "Or", "Not", "Iff", "True", "False", "Exists",
    "Bool.true", "Bool.false", "and", "or", "not", "xor", "Decidable.decide",
    "ite", "dite", "cond", "BEq.beq", "bne",
])
AUTO_SUFFIXES = frozenset([
    "injEq", "sizeOf_spec", "inj", "eq_def", "eq_unfold", "congr_simp", "induct",
    "induct_unfolding", "fun_cases", "fun_cases_unfolding", "fun_induct", "noConfusion",
])
AUTO_COMPONENTS = frozenset([
    "brecOn", "below", "ibelow", "binductionOn", "casesOn", "recOn", "rec", "noConfusionType",
])
MOTIF_MIN, MOTIF_MAX = 12, 60
MOTIF_STATEMENT_CAP = 4000
DIGEST_BYTES = 16


class RefusedInput(Exception):
    """Raised when an export is malformed; callers must fail closed."""


# --- export loading ----------------------------------------------------------------------------

def parse_sexpr(s):
    stack = [[]]
    i, n = 0, len(s)
    while i < n:
        ch = s[i]
        if ch == "(":
            stack.append([])
            i += 1
        elif ch == ")":
            if len(stack) < 2:
                raise RefusedInput("unbalanced S-expression")
            top = stack.pop()
            stack[-1].append(tuple(top))
            i += 1
        elif ch == " ":
            i += 1
        else:
            j = i
            while j < n and s[j] not in " ()":
                j += 1
            stack[-1].append(s[i:j])
            i = j
    if len(stack) != 1 or len(stack[0]) != 1:
        raise RefusedInput("unbalanced S-expression")
    return stack[0][0]


class Dump:
    """One KernelDump export: constants plus the name table they are indexed through."""

    def __init__(self, path):
        self.path = path
        self.consts = []
        self.names = {}
        self.strs = {}
        ended = None
        with open(path, encoding="utf-8") as fh:
            for line in fh:
                rec = json.loads(line)
                kind = rec.get("r")
                if kind == "const":
                    self.consts.append(rec)
                elif kind == "name":
                    self.names[rec["id"]] = rec
                elif kind == "str":
                    self.strs[rec["id"]] = rec["s"]
                elif kind == "end":
                    ended = rec["count"]
                else:
                    raise RefusedInput(f"unknown record kind in {path}")
        if ended is None or ended != len(self.consts):
            raise RefusedInput(f"truncated export {path}: {ended} declared, {len(self.consts)} read")
        for rec in self.consts:
            if rec["id"] not in self.names:
                raise RefusedInput(f"constant without name record in {path}")

    def name(self, cid):
        return self.names[cid]["n"]

    def sig(self, cid):
        return self.names[cid].get("sig", "")

    def module(self, cid):
        return self.names[cid].get("mod", "")


def in_population(name):
    """Pinned rule: an authored theorem has no `_`-prefixed component and no auto-generated suffix."""
    parts = name.split(".")
    if any(p.startswith("_") or p in AUTO_COMPONENTS for p in parts):
        return False
    last = parts[-1]
    if last in AUTO_SUFFIXES:
        return False
    if last.startswith("eq_") and last[3:].isdigit():
        return False
    return True


# --- explicit view -----------------------------------------------------------------------------

UNIT_SEP = "::"


def const_key(dump, cid, unit, unit_modules):
    """Self-contained constant key: the bare name for a prelude constant, `unit::name` for a
    constant declared by the unit under study."""
    nm = dump.name(cid)
    if unit is not None and dump.module(cid) in unit_modules:
        return unit + UNIT_SEP + nm
    return nm


def view(e, dump, unit=None, unit_modules=frozenset()):
    """Raw kernel tree -> explicit view: mdata is already gone, implicit/instance arguments of
    constant heads are erased, numerals collapse to literals.  Constants become self-contained
    keys (see `const_key`), so a view no longer needs its export to be interpreted."""
    if isinstance(e, str):
        if not e.startswith("#"):
            raise RefusedInput(f"unexpected atom {e!r}")
        return ("v", int(e[1:]))
    tag = e[0]
    if tag == "C":
        return ("c", const_key(dump, int(e[1]), unit, unit_modules))
    if tag == "S":
        return ("sort", "Prop" if e[1] == "0" else "Type")
    if tag == "N":
        return ("lit", "n" + e[1])
    if tag == "T":
        return ("lit", "s" + e[1])
    if tag == "A":
        f, args = e[1], e[2:]
        if isinstance(f, tuple) and f[0] == "C":
            cid = int(f[1])
            sig = dump.sig(cid)
            kept = [a for j, a in enumerate(args) if j >= len(sig) or sig[j] == "d"]
            if dump.name(cid) == "OfNat.ofNat" and len(kept) == 1 and isinstance(kept[0], tuple) \
                    and kept[0][0] == "N":
                return ("lit", "n" + kept[0][1])
            head = ("c", const_key(dump, cid, unit, unit_modules))
        else:
            kept = list(args)
            head = view(f, dump, unit, unit_modules)
        if not kept:
            return head
        return ("app", head) + tuple(view(a, dump, unit, unit_modules) for a in kept)
    if tag == "P":
        return ("pi", view(e[2], dump, unit, unit_modules), view(e[3], dump, unit, unit_modules))
    if tag == "L":
        return ("lam", view(e[2], dump, unit, unit_modules), view(e[3], dump, unit, unit_modules))
    if tag == "Z":
        return ("let", view(e[1], dump, unit, unit_modules), view(e[2], dump, unit, unit_modules),
                view(e[3], dump, unit, unit_modules))
    if tag == "J":
        return ("proj", const_key(dump, int(e[1]), unit, unit_modules), int(e[2]),
                view(e[3], dump, unit, unit_modules))
    raise RefusedInput(f"unexpected node tag {tag!r}")


def size(v):
    t = v[0]
    if t in ("v", "c", "lit", "sort"):
        return 1
    if t == "app":
        return 1 + sum(size(x) for x in v[1:])
    if t in ("pi", "lam"):
        return 1 + size(v[1]) + size(v[2])
    if t == "let":
        return 1 + size(v[1]) + size(v[2]) + size(v[3])
    if t == "proj":
        return 1 + size(v[3])
    raise RefusedInput("bad view node")


def has_bvar(v):
    t = v[0]
    if t == "v":
        return True
    if t in ("c", "lit", "sort"):
        return False
    if t == "proj":
        return has_bvar(v[3])
    return any(has_bvar(x) for x in v[1:])


# --- canonical forms ---------------------------------------------------------------------------

def canon(v, label, depth0=None):
    """Canonical string of a view tree.

    `label(kind, payload)` returns either a fixed token (kept symbol) or None (abstract it
    positionally).  With `depth0` set the tree is treated as an open subterm: bound variables
    that point outside it are renumbered `$k` by first occurrence."""
    cmap, lmap, out = {}, {}, []
    open_term = depth0 is not None

    def go(x, d):
        t = x[0]
        if t == "v":
            i = x[1]
            if open_term and i >= d:
                out.append("$%d" % lmap.setdefault(i - d, len(lmap)))
            else:
                out.append("v%d" % i)
        elif t == "c":
            tok = label("c", x[1])
            out.append(tok if tok is not None else "c%d" % cmap.setdefault(("c", x[1]), len(cmap)))
        elif t == "lit":
            tok = label("lit", x[1])
            out.append(tok if tok is not None else "#")
        elif t == "sort":
            out.append(x[1])
        elif t == "app":
            out.append("(")
            for ch in x[1:]:
                go(ch, d)
            out.append(")")
        elif t == "pi" or t == "lam":
            out.append("(A" if t == "pi" else "(L")
            go(x[1], d)
            go(x[2], d + 1)
            out.append(")")
        elif t == "let":
            out.append("(Z")
            go(x[1], d)
            go(x[2], d)
            go(x[3], d + 1)
            out.append(")")
        elif t == "proj":
            tok = label("proj", x[1])
            if tok is None:
                tok = "p%d" % cmap.setdefault(("p", x[1]), len(cmap))
            out.append("(J%s.%d" % (tok, x[2]))
            go(x[3], d)
            out.append(")")
        else:
            raise RefusedInput("bad view node")

    go(v, 0)
    return " ".join(out)


def n2_label(kind, payload):
    """N2 "schema": keep only the logical core; abstract every other constant and literal."""
    if kind == "c" and payload in LOGICAL_CORE:
        return payload
    return None


def n1_label(kind, payload):
    """N1 "typed shape": keep prelude constants and literal values; abstract unit constants."""
    if kind == "lit":
        return payload
    if UNIT_SEP in payload:
        return None
    return payload


def digest(s):
    return hashlib.sha256(s.encode("utf-8")).digest()[:DIGEST_BYTES]


def subterms(v):
    """Every non-leaf subterm with its size (post-order, so sizes are computed once)."""
    out = []

    def go(x):
        t = x[0]
        if t in ("v", "c", "lit", "sort"):
            return 1
        if t == "proj":
            n = 1 + go(x[3])
        else:
            n = 1 + sum(go(ch) for ch in x[1:])
        out.append((x, n))
        return n

    go(v)
    return out


def motifs(v, label):
    """Digests of the canonical open-term forms of all subterms of pinned size."""
    found = set()
    for sub, n in subterms(v):
        if MOTIF_MIN <= n <= MOTIF_MAX:
            found.add(digest(canon(sub, label, depth0=0)))
    return found


# --- statistics --------------------------------------------------------------------------------

def recurrence(items, exclude=frozenset()):
    """items: list of (unit, form).  Fraction of items whose form occurs in >= 2 units and is not
    in `exclude`.  Returns (Fraction, hits, total)."""
    units = defaultdict(set)
    for u, f in items:
        units[f].add(u)
    hits = sum(1 for u, f in items if len(units[f]) >= 2 and f not in exclude)
    total = len(items)
    return (Fraction(hits, total) if total else Fraction(0), hits, total)


def motif_sharing(unit_motifs, exclude=frozenset(), min_motifs=20):
    """unit_motifs: {unit: set(digest)}.  Macro-mean over units with >= min_motifs motifs of the
    fraction of the unit's motifs found in another unit and not in `exclude`."""
    owners = defaultdict(int)
    for ms in unit_motifs.values():
        for m in ms:
            owners[m] += 1
    fracs = {}
    for u, ms in unit_motifs.items():
        if len(ms) < min_motifs:
            continue
        shared = sum(1 for m in ms if owners[m] >= 2 and m not in exclude)
        fracs[u] = Fraction(shared, len(ms))
    mean = sum(fracs.values(), Fraction(0)) / len(fracs) if fracs else Fraction(0)
    return mean, fracs


# --- null surrogates ---------------------------------------------------------------------------

def slots(v):
    """Label slots of a view tree in traversal order: non-core application heads, and every
    other non-core, non-sort leaf."""
    heads, leaves = [], []

    def go(x, is_head):
        t = x[0]
        if t == "c":
            if x[1] in LOGICAL_CORE:
                return
            (heads if is_head else leaves).append(x)
        elif t in ("v", "lit"):
            leaves.append(x)
        elif t == "sort":
            return
        elif t == "app":
            go(x[1], True)
            for ch in x[2:]:
                go(ch, False)
        elif t == "proj":
            go(x[3], False)
        else:
            for ch in x[1:]:
                go(ch, False)

    go(v, False)
    return heads, leaves


def rebuild(v, heads, leaves):
    """Inverse of `slots`: the same skeleton with labels taken from the two sequences."""
    hi, li = iter(heads), iter(leaves)

    def go(x, is_head):
        t = x[0]
        if t == "c":
            if x[1] in LOGICAL_CORE:
                return x
            return next(hi) if is_head else next(li)
        if t in ("v", "lit"):
            return next(li)
        if t == "sort":
            return x
        if t == "app":
            return ("app", go(x[1], True)) + tuple(go(ch, False) for ch in x[2:])
        if t == "proj":
            return ("proj", x[1], x[2], go(x[3], False))
        return (t,) + tuple(go(ch, False) for ch in x[1:])

    out = go(v, False)
    if next(hi, None) is not None or next(li, None) is not None:
        raise RefusedInput("surrogate rebuild did not consume every label")
    return out


def surrogate_4b(views, rng):
    """Tier-4B: shuffle labels inside each statement (skeleton and label multiset preserved)."""
    out = []
    for v in views:
        heads, leaves = slots(v)
        rng.shuffle(heads)
        rng.shuffle(leaves)
        out.append(rebuild(v, heads, leaves))
    return out


def surrogate_4a(views, rng):
    """Tier-4A: permute labels across the whole pool (only skeletons and the pooled label
    frequencies are preserved)."""
    all_heads, all_leaves, counts = [], [], []
    for v in views:
        heads, leaves = slots(v)
        all_heads.extend(heads)
        all_leaves.extend(leaves)
        counts.append((len(heads), len(leaves)))
    rng.shuffle(all_heads)
    rng.shuffle(all_leaves)
    out, hp, lp = [], 0, 0
    for v, (nh, nl) in zip(views, counts):
        out.append(rebuild(v, all_heads[hp:hp + nh], all_leaves[lp:lp + nl]))
        hp += nh
        lp += nl
    return out


def p_value(observed, null_values):
    """Exact one-sided permutation p-value (1 + #null >= obs) / (1 + n)."""
    ge = sum(1 for x in null_values if x >= observed)
    return Fraction(1 + ge, 1 + len(null_values))


def make_rng(seed_text):
    return random.Random(int.from_bytes(hashlib.sha256(seed_text.encode()).digest()[:8], "big"))
