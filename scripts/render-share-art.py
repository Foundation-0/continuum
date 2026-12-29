"""Render the link-preview card and icon into share/, as base64 text.

The card is the site's own figure: the 600-cell, a solid in four dimensions
with 120 corners and 720 edges, turned in four dimensions and cast into two.
Needs Pillow. Run from the repository root.
"""
import base64
import itertools
import math
from io import BytesIO
from pathlib import Path

from PIL import Image, ImageChops, ImageDraw, ImageFilter

PHI = (1 + math.sqrt(5)) / 2
GROUND = (10, 9, 17)
WHEEL = [(255, 158, 56), (255, 69, 115), (116, 102, 255), (41, 204, 189)]  # the site's phase colours


def phase(h):
    h = (h % 1) * 4
    a, b, f = WHEEL[int(h)], WHEEL[(int(h) + 1) % 4], h - int(h)
    f = f * f * (3 - 2 * f)
    return tuple(x + (y - x) * f for x, y in zip(a, b))


def corners():
    out = {tuple(s if i == k else 0.0 for i in range(4)) for k in range(4) for s in (1.0, -1.0)}
    out |= set(itertools.product((0.5, -0.5), repeat=4))
    even = [p for p in itertools.permutations(range(4)) if sum(p[i] > p[j] for i in range(4) for j in range(i + 1, 4)) % 2 == 0]
    for signs in itertools.product((1, -1), repeat=3):
        v = (PHI / 2 * signs[0], 0.5 * signs[1], signs[2] / (2 * PHI), 0.0)
        out |= {tuple(v[p[i]] for i in range(4)) for p in even}
    return sorted(out)


def turn(v, a, b, t):
    v = list(v)
    v[a], v[b] = math.cos(t) * v[a] - math.sin(t) * v[b], math.sin(t) * v[a] + math.cos(t) * v[b]
    return v


def card(w=1200, h=630, k=2):
    V = corners()
    E = [(i, j) for i in range(120) for j in range(i) if abs(sum(x * y for x, y in zip(V[i], V[j])) - PHI / 2) < 1e-9]
    assert len(V) == 120 and len(E) == 720
    P = []
    for v in V:
        x, y, z, q = turn(turn(turn(turn(v, 0, 3, 0.55), 2, 3, 0.34), 0, 2, 0.4), 1, 2, 0.3)
        s = 2.4 / (2.4 - q)
        s2 = 3.6 / (3.6 - z * s)
        P.append((w * k / 2 + x * s * s2 * 252 * k, h * k / 2 - y * s * s2 * 252 * k, 0.5 + 0.44 * v[3], s * s2))
    lines, stars = Image.new("RGB", (w * k, h * k)), Image.new("RGB", (w * k, h * k))
    D, S = ImageDraw.Draw(lines), ImageDraw.Draw(stars)
    for i, j in sorted(E, key=lambda e: P[e[0]][3] + P[e[1]][3]):
        a, b = P[i], P[j]
        g = min(1.0, 0.30 * ((a[3] + b[3]) / 2) ** 1.6)
        D.line((a[0], a[1], b[0], b[1]), fill=tuple(int(c * g) for c in phase((a[2] + b[2]) / 2)), width=round(1.2 * k * (a[3] + b[3]) / 2))
    for x, y, u, s in P:
        r = 2.6 * k * s
        S.ellipse((x - r, y - r, x + r, y + r), fill=tuple(int(c * 0.45 + 255 * 0.55) for c in phase(u)))
    im = Image.new("RGB", (w * k, h * k), GROUND)
    for layer, blur, times in ((lines, 0, 1), (lines, 9, 2), (stars, 0, 1), (stars, 7, 1), (stars, 30, 3)):
        glow = layer.filter(ImageFilter.GaussianBlur(blur * k / 2)) if blur else layer
        for _ in range(times):
            im = ImageChops.add(im, glow)
    return im.resize((w, h), Image.LANCZOS)


def icon(n=180, k=4):
    im = Image.new("RGB", (n * k, n * k), GROUND)
    d = ImageDraw.Draw(im)
    a, b, wide = 34 * k, (n - 34) * k, 22 * k
    for i, c in enumerate(WHEEL):
        d.arc((a, a, b, b), -90 + 90 * i, 90 * i, fill=c, width=wide)
    return im.resize((n, n), Image.LANCZOS)


for name, im, fmt in (("continuum-card.jpg", card(), "JPEG"), ("continuum-icon.png", icon(), "PNG")):
    out = BytesIO()
    im.save(out, fmt, quality=88, optimize=True)
    Path("share", name + ".b64").write_bytes(base64.encodebytes(out.getvalue()))
    print(name, len(out.getvalue()))
