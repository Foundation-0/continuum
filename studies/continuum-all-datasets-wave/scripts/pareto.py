"""Draw the loss attainable under each payload cap as a standalone SVG."""

import argparse
import json
from math import log2
from pathlib import Path
from xml.sax.saxutils import escape

NAMES = {
    "D1": "FlyEM hubs", "D2": "TESS and Gaia", "D3": "Scientific heritage",
    "D4a": "RoPE keys", "D4b": "KV heads", "D5": "Brillouin surfaces",
    "D5b": "Lattice frames", "D6": "abc triples", "D7": "Jing Fang pitches",
}
WIDTH, HEIGHT = 350, 172
INK, MUTED = "#122b45", "#486077"


def label(x, y, text, size=15, color=INK, weight=400, anchor="start"):
    print(f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" '
          f'font-weight="{weight}" text-anchor="{anchor}">{escape(text)}</text>')


def curve(points, entries):
    # Sort equal-rate candidates by loss and retain only strict improvements.
    commands, best = [], float("inf")
    for bits, loss in sorted(points):
        if loss >= best:
            continue
        x = WIDTH*(log2(bits/entries)+7)/13
        y = HEIGHT*(1-loss)
        commands.append(f"H{x:.2f}V{y:.2f}" if commands else f"M{x:.2f},{y:.2f}")
        best = loss
    return "".join(commands) + f"H{WIDTH}"


def panel(row, index):
    key, codec = row["id"], row["codec"]
    fixed = codec["fixed"]
    entries = codec["rows"]*row["metadata"]["shape"][1]
    ratio = fixed["mse"]/fixed["plain_budget_mse"]
    print(f'<g transform="translate({89+397*(index%3)} {183+250*(index//3)})">')
    label(0, -17, key, 15, MUTED, 700)
    label(40, -17, NAMES[key], 18, INK, 700)
    label(WIDTH, -17, f"{ratio:.2f}× plain", 15, MUTED, 400, "end")
    for tick in range(5):
        y = HEIGHT*tick/4
        print(f'<path class="grid" d="M0,{y}h{WIDTH}"/>')
        if index % 3 == 0:
            label(-10, y+5, f"{1-tick/4:g}", 14, MUTED, anchor="end")
    for power in range(-6, 7, 2):
        x = WIDTH*(power+7)/13
        print(f'<path class="grid" d="M{x:.2f},0v{HEIGHT}"/>')
        tick = f"1/{2**(-power)}" if power < 0 else str(2**power)
        label(round(x, 2), HEIGHT+20, tick, 14, MUTED, anchor="middle")
    for name in ("svd32", "uniform", "plain", "adaptive"):
        if name in ("uniform", "svd32"):
            points = codec[name]
        else:
            points = [(p["bits"], p["sse"]/codec["energy"]) for p in codec[name]]
        print(f'<path class="{name}" d="{curve(points, entries)}"/>')
    x = WIDTH*(log2(fixed["bits"]/entries)+7)/13
    y = HEIGHT*(1-fixed["mse"])
    print(f'<circle class="fixed" cx="{x:.2f}" cy="{y:.2f}" r="5.5"/></g>')


def render(rows):
    print('''<svg xmlns="http://www.w3.org/2000/svg" width="1260" height="944"
     viewBox="0 0 1260 944" role="img" aria-labelledby="title description">
<title id="title">Reconstruction error by coding budget</title>
<desc id="description">Nine step charts compare plain and adaptive low-rank codes,
uniform quantization and single-precision SVD. A dot marks the fixed wrap code.</desc>
<style>
text { font-family: "DejaVu Sans", Arial, sans-serif }
path { fill: none; stroke-linejoin: round; stroke-width: 2.7 }
.grid { stroke: #d9e2ea; stroke-width: 1 }
.plain { stroke: #104d89; stroke-width: 3.6 }
.adaptive { stroke: #f18c24; stroke-dasharray: 6 5 }
.uniform { stroke: #008369 }
.svd32 { stroke: #905abc }
.fixed { fill: #bd1749; stroke: white; stroke-width: 1.6 }
</style>
<rect width="1260" height="944" fill="white"/>''')
    label(55, 41, "Reconstruction error by coding budget", 29, INK, 700)
    label(55, 72, "Each step gives the lowest error within budget. Ratios compare the fixed "
          "code with the best plain code at the same cost.", 17, MUTED)
    for x, name, title in [(55, "plain", "Plain dyadic"), (280, "adaptive", "Adaptive wraps"),
                           (540, "uniform", "Uniform"), (735, "svd32", "SVD32")]:
        print(f'<path class="{name}" d="M{x},107h41"/>')
        label(x+52, 113, title, 17)
    print('<circle class="fixed" cx="923" cy="107" r="6"/>')
    label(940, 113, "Fixed wraps (r, b, q) = (2, 3, 2)", 17)
    print('<g transform="translate(24 519) rotate(-90)">')
    label(0, 0, "Squared error / input energy", 17, INK, 700, "middle")
    print('</g>')
    for i, key in enumerate(NAMES):
        panel(rows[key], i)
    label(661, 921, "Budget in bits per entry (log scale)", 17, INK, 700, "middle")
    print('</svg>')


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    default = Path(__file__).resolve().parents[1] / "fixtures/results.json"
    parser.add_argument("results", type=Path, nargs="?", default=default)
    report = json.loads(parser.parse_args().results.read_text(encoding="utf8"))
    render({row["id"]: row for row in report["rows"]})
