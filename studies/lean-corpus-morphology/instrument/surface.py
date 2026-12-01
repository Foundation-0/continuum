#!/usr/bin/env python3
"""Instrument S: name-free morphology of Lean theorem statements read from source text.

A second instrument for the lean-corpus-morphology study.  It shares no code with
`morphology.py` / `KernelDump.lean`: it never runs Lean, it reads `.lean` files as text, cuts
out the statement of every `theorem` / `lemma`, and replaces every token outside a pinned
logical vocabulary by a positional placeholder (numerals by `#`).

Known, accepted differences from instrument K: variables introduced by `variable` commands and
auto-bound implicits are invisible here; notation is not unfolded; bound variables and constants
are both just "identifiers".  The two instruments are compared on the pre-registered statistic,
not token by token.

Standard library only.
"""
import hashlib
import os
import re
from collections import defaultdict
from fractions import Fraction

KEEP = frozenset([
    "∀", "∃", "λ", "=>", ",", ":", "(", ")", "[", "]", "{", "}", "⟨", "⟩", "→", "↔", "∧", "∨",
    "¬", "=", "≠", "!=", "==", "&&", "||", "!", "if", "then", "else", "let", "in", ";",
    "Prop", "Type", "Sort", "True", "False", "true", "false", "∃!", "by", "decide",
])
ALIASES = {"->": "→", "<->": "↔", "/\\": "∧", "\\/": "∨", "forall": "∀", "exists": "∃",
           "fun": "λ", "↦": "=>"}
DECL_RE = re.compile(r"(?<![\w.'])(theorem|lemma)\s+([^\s:({\[]+)")
TOKEN_RE = re.compile(
    r"\s+|(?P<num>\d+(?:\.\d+)?)|(?P<id>[^\W\d][\w.'!?₀-₉]*|«[^»]*»)"
    r"|(?P<sym><->|->|/\\|\\/|:=|=>|==|!=|&&|\|\||<=|>=|∃!|.)", re.S)
OPEN, CLOSE = "([{⟨", ")]}⟩"
DIGEST_BYTES = 16


def strip_comments(text):
    """Remove `--` line comments and (nested) `/- -/` block comments; keep string literals."""
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        two = text[i:i + 2]
        if depth:
            if two == "/-":
                depth += 1
                i += 2
            elif two == "-/":
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif two == "/-":
            depth = 1
            i += 2
        elif two == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1])
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def statement_end(text, start):
    """Index of the top-level `:=` (or pattern-matching `|` at line start) ending a statement."""
    depth, i, n = 0, start, len(text)
    while i < n:
        ch = text[i]
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth -= 1
        elif ch == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            i = j
        elif depth <= 0:
            if text.startswith(":=", i):
                return i
            if ch == "|" and text[:i].rstrip(" \t").endswith("\n"):
                return i
            if text.startswith("\ntheorem ", i) or text.startswith("\nlemma ", i) \
                    or text.startswith("\ndef ", i) or text.startswith("\nend ", i):
                return None
        i += 1
    return None


def statements(text):
    """Yield (name, statement_text) for every theorem/lemma in a source text."""
    text = strip_comments(text)
    for m in DECL_RE.finditer(text):
        end = statement_end(text, m.end())
        if end is None:
            continue
        yield m.group(2), text[m.end():end]


def tokens(stmt):
    out = []
    for m in TOKEN_RE.finditer(stmt):
        if m.lastgroup is None:
            continue
        tok = m.group(m.lastgroup)
        out.append((m.lastgroup, ALIASES.get(tok, tok)))
    return out


def has_binder(toks):
    """A statement is 'quantified' when it binds a name: an explicit quantifier/lambda, or a
    signature binder group `(x : T)` / `{x : T}` / `[..]` before the main colon."""
    depth = 0
    for kind, tok in toks:
        if tok in ("∀", "∃", "λ", "∃!"):
            return True
        if tok in OPEN:
            depth += 1
        elif tok in CLOSE:
            depth -= 1
        elif tok == ":" and depth > 0:
            return True
    return False


def schema(toks):
    """Positional abstraction of a token list (the surface analogue of the N2 form)."""
    names, out = {}, []
    for kind, tok in toks:
        if kind == "num":
            out.append("#")
        elif tok in KEEP:
            out.append(tok)
        else:
            out.append("t%d" % names.setdefault(tok, len(names)))
    return " ".join(out)


def digest(s):
    return hashlib.sha256(s.encode("utf-8")).digest()[:DIGEST_BYTES]


def scan_file(path):
    """[(name, quantified?, schema digest)] for one source file."""
    with open(path, encoding="utf-8") as fh:
        text = fh.read()
    out = []
    for name, stmt in statements(text):
        toks = tokens(stmt)
        if not toks:
            continue
        out.append((name, has_binder(toks), digest(schema(toks))))
    return out


def scan_tree(root):
    out = []
    for dp, dn, fn in os.walk(root):
        dn.sort()
        for f in sorted(fn):
            if f.endswith(".lean"):
                out.extend(scan_file(os.path.join(dp, f)))
    return out


def recurrence(items, exclude=frozenset()):
    """items: [(unit, form)].  Fraction whose form occurs in >= 2 units and is not excluded."""
    units = defaultdict(set)
    for u, f in items:
        units[f].add(u)
    hits = sum(1 for u, f in items if len(units[f]) >= 2 and f not in exclude)
    return (Fraction(hits, len(items)) if items else Fraction(0)), hits, len(items)
