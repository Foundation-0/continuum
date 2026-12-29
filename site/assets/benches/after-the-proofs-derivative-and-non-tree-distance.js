// Resistance as distance. Ground one node, solve L·v = current, and read R(i, j) between four probes.
// Add opposite pairs three ways: on a tree the two largest sums always tie. A closed loop can open a gap.
import { solve } from "./_g5.js";
export function potentials(n, edges, from, to) { // v with v[to] = 0 for one unit of current; null if cut off
  const L = Array.from({ length: n }, () => Array(n).fill(0)); for (const [a, b] of edges) { L[a][a]++; L[b][b]++; L[a][b]--; L[b][a]--; }
  const seen = new Set([from]), q = [from]; while (q.length) { const a = q.pop(); for (const [x, y] of edges) for (const [u, v] of [[x, y], [y, x]]) if (u === a && !seen.has(v)) { seen.add(v); q.push(v); } } if (!seen.has(to)) return null;
  const ids = [...seen].filter((i) => i !== to); if (!ids.length) return Array(n).fill(0); const r = solve(ids.map((i) => ids.map((j) => L[i][j])), ids.map((i) => +(i === from))), v = Array(n).fill(0); ids.forEach((i, k) => (v[i] = r[k])); return v;
}
export const PAIRS = [[0, 1, 2, 3], [0, 2, 1, 3], [0, 3, 1, 2]];
export function fourPoint(n, edges, p) { const R = (a, b) => (p[a] === p[b] ? 0 : potentials(n, edges, p[a], p[b])?.[p[a]] ?? Infinity), sums = PAIRS.map(([a, b, c, d]) => R(a, b) + R(c, d)), o = [...sums].sort((a, b) => b - a); return { sums, gap: o[0] - o[1] }; }

const COLS = 5, ROWS = 4, n = COLS * ROWS, ALL = []; for (let i = 0; i < n; i++) { if (i % COLS < COLS - 1) ALL.push([i, i + 1]); if (i + COLS < n) ALL.push([i, i + COLS]); }
export function randomTree(rand = Math.random) { const id = Array.from({ length: n }, (_, i) => i), f = (i) => (id[i] === i ? i : (id[i] = f(id[i]))), on = ALL.map(() => false), o = ALL.map((_, i) => [rand(), i]).sort((a, b) => a[0] - b[0]); for (const [, i] of o) { const [a, b] = ALL[i].map(f); if (a !== b) { id[a] = b; on[i] = true; } } return on; }
const live = (s) => ALL.filter((_, i) => s.on[i]), solveAll = (s) => { const E = live(s); s.f = fourPoint(n, E, s.p); s.loops = E.length > 0 && (() => { const id = Array.from({ length: n }, (_, i) => i), f = (i) => (id[i] === i ? i : f(id[i])); return E.some(([a, b]) => { const x = f(a), y = f(b); id[x] = y; return x === y; }); })();
  s.flow = PAIRS.map(([a, b, c, d]) => { const u = potentials(n, E, s.p[a], s.p[b]), v = potentials(n, E, s.p[c], s.p[d]); return ALL.map(([i, j], k) => (s.on[k] ? [u, v].map((z) => (z ? z[i] - z[j] : 0)) : [0, 0])); }); };
const ring = () => ALL.map(([a, b]) => { const out = (i) => i % COLS === 0 || i % COLS === COLS - 1 || i < COLS || i >= n - COLS; return out(a) && out(b) && (a % COLS === b % COLS ? a % COLS === 0 || a % COLS === COLS - 1 : a < COLS || a >= n - COLS); });
const lay = (g) => { const h = g.h * 0.63, k = Math.min((g.w - 56) / (COLS - 1), (h - 56) / (ROWS - 1)), x = g.w / 2 - (k * (COLS - 1)) / 2, y = h / 2 - (k * (ROWS - 1)) / 2 + 6; return { k, h, at: (i) => [x + k * (i % COLS), y + k * Math.floor(i / COLS)] }; };
const HUE = [0.55, 0.75, 0.02], NAME = ["A–B and C–D", "A–C and B–D", "A–D and B–C"];
export default {
  live: true, touch: "none",
  controls: [
    { type: "button", label: "One big loop", act: (s) => { s.on = ring(); s.p = [0, 4, 19, 15]; solveAll(s); } }, { type: "button", label: "Grow a random tree", act: (s) => { s.on = randomTree(); solveAll(s); } },
    { type: "button", label: "One small square", act: (s) => { s.on = ALL.map(([a, b]) => [6, 7, 11, 12].includes(a) && [6, 7, 11, 12].includes(b)); s.p = [6, 7, 12, 11]; solveAll(s); } }, { type: "button", label: "Fill every link", act: (s) => { s.on = ALL.map(() => true); solveAll(s); } },
  ],
  init(s) { s.on = ring(); s.p = [0, 4, 19, 15]; solveAll(s); },
  down(s, g) { const f = lay(g), { x, y } = s.pointer; s.grip = s.p.findIndex((i) => { const q = f.at(i); return Math.hypot(q[0] - x, q[1] - y) < 24; }); if (s.grip >= 0) return;
    let best = f.k * 0.35, k = -1; ALL.forEach(([a, b], i) => { const p = f.at(a), q = f.at(b), d = Math.hypot((p[0] + q[0]) / 2 - x, (p[1] + q[1]) / 2 - y); if (d < best) { best = d; k = i; } }); if (k >= 0) { s.on[k] = !s.on[k]; solveAll(s); } },
  drag(s, g) { if (!(s.grip >= 0)) return; const f = lay(g); for (let i = 0; i < n; i++) { const q = f.at(i); if (Math.hypot(q[0] - s.pointer.x, q[1] - s.pointer.y) < f.k * 0.45 && !s.p.includes(i)) { s.p[s.grip] = i; solveAll(s); } } },
  draw(g, s) {
    const f = lay(g), { ctx } = g, turn = Math.floor(g.t / 3.2) % 3, fl = s.flow[turn], hue = HUE[turn], hover = s.pointer.over && s.pointer.y < f.h;
    ALL.forEach(([a, b], i) => { const p = f.at(a), q = f.at(b); if (!s.on[i]) { if (hover) g.dash(p, q, "rgba(200,190,215,.2)"); return; } g.line([p, q], "rgba(243,236,223,.3)", 3);
      fl[i].forEach((c, z) => { if (Math.abs(c) < 1e-9) return; const m = 4; g.line([p, q], g.phase(hue, 0.55 * Math.min(1, Math.abs(c))), 1 + 4 * Math.abs(c)); for (let j = 0; j < m; j++) { const u = (((j + g.t * 1.7 * c + z / 2) / m) % 1 + 1) % 1; g.glow(g.lerp(p[0], q[0], u), g.lerp(p[1], q[1], u), 15, hue, 0.35 + 0.65 * Math.abs(c)); } }); });
    for (let i = 0; i < n; i++) g.dot(...f.at(i), 3, "rgba(200,190,215,.7)");
    s.p.forEach((i, k) => { const [x, y] = f.at(i); g.dot(x, y, 15, g.ground); g.ring(x, y, 15, g.ink, 2); g.text("ABCD"[k], x, y + 5, { size: 15, align: "center", color: g.ink, weight: 600 }); });
    // Three sums as bars. The gap between the two longest is the whole story.
    const { sums, gap } = s.f, fin = sums.filter(Number.isFinite), top = Math.max(1, ...fin), x0 = 18, lw = g.w < 480 ? 98 : 122, W = g.w - x0 - lw - 64, y0 = f.h + 28, dy = (g.h - y0 - 8) / 3, o = [...fin].sort((a, b) => b - a), X = (v) => x0 + lw + (v / top) * W;
    if (gap > 1e-6 && Number.isFinite(gap)) { const G = ctx.createLinearGradient(X(o[1]), 0, X(o[0]), 0); G.addColorStop(0, "rgba(243,236,223,.05)"); G.addColorStop(1, "rgba(243,236,223,.3)"); ctx.fillStyle = G; ctx.fillRect(X(o[1]), y0 - 8, X(o[0]) - X(o[1]), dy * 3); for (const v of [o[0], o[1]]) g.line([[X(v), y0 - 8], [X(v), y0 - 8 + dy * 3]], g.ink, 1.2); g.text("gap", (X(o[0]) + X(o[1])) / 2, y0 - 14, { size: 13, align: "center", color: g.ink }); }
    else if (fin.length === 3) { g.line([[X(o[0]), y0 - 8], [X(o[0]), y0 - 8 + dy * 3]], g.ink, 1.2); g.text("tied", X(o[0]), y0 - 14, { size: 13, align: "center", color: g.ink }); }
    sums.forEach((v, i) => { const y = y0 + dy * i + dy * 0.36, on = i === turn; g.text(NAME[i], x0, y + 5, { size: 14, color: on ? g.ink : g.dim }); if (!Number.isFinite(v)) return g.text("cut off", x0 + lw, y + 5, { size: 14 }); g.line([[X(0), y], [Math.max(X(0), X(v) - 3), y]], g.phase(HUE[i], on ? 1 : 0.6), 7); if (on) g.glow(X(v) - 3, y, 22, HUE[i], 0.9); g.text(v.toFixed(2), X(top) + 12, y + 5, { size: 14, mono: true, color: on ? g.ink : g.dim }); });
  },
  read: (s) => [["Gap between the two largest sums", Number.isFinite(s.f.gap) ? (s.f.gap < 1e-9 ? "0" : s.f.gap.toFixed(4)) : "no reading", s.f.gap < 1e-9 ? "still" : "moves"], ["Wires", String(live(s).length)]],
  say: (s) => !Number.isFinite(s.f.gap) || Number.isNaN(s.f.gap) ? "One of the four letters is cut off from another. Tap between two dots to add a wire." : s.f.gap > 1e-9 ? "Distance here is electrical resistance. The two largest sums differ, and that proves no family tree could give these distances. Tap a wire to cut the loop." : s.loops ? "There is a loop, but these four letters cannot feel it: their distances still fit a family tree. Move a letter, or close another loop." : "No loops anywhere, so this is a tree, and the two largest sums tie exactly. Tap between two dots to close a loop.",
};
