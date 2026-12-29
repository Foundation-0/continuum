// Springs run from an atom to its 2n(n-1) neighbours (arrows with two entries ±1 in n dimensions).
// Radius = the stiffness sum over springs of (spring · direction)^4, on a turning three-dimensional slice.
import { blob, turn, square, dot, unit, still, label } from "./_g3.js";
import { rng, gauss } from "../math.js";

export function springs(n) { const out = []; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) for (const a of [1, -1]) for (const b of [1, -1]) { const v = Array(n).fill(0); v[i] = a; v[j] = b; out.push(v); } return out; }
export const stiffness = (V, u) => { let s = 0; for (const v of V) { const d = dot(v, u); s += d * d * d * d; } return s; }; // = 12|u|^4 + (4n-16) Σ u_i^4
export const formula = (u) => 12 * dot(u, u) ** 2 + (4 * u.length - 16) * u.reduce((s, x) => s + x ** 4, 0);
const slice = (n, r) => { if (n === 3) return [[1, 0, 0], [0, 1, 0], [0, 0, 1]]; const F = []; for (let i = 0; i < 3; i++) F.push(square(Array.from({ length: n }, () => gauss(r)), ...F)); return F; };
function reset(s) { const r = s.r; s.from = slice(s.n, r); s.to = slice(s.n, r); s.u = 0; s.S = springs(s.n); s.dirty = true; }

export default {
  live: true,
  controls: [
    { id: "n", label: "Number of dimensions", min: 3, max: 8, step: 1, value: 3, act: reset },
    { type: "button", label: "The smooth one, n = 4", act: (s) => { s.set("n", 4); reset(s); } },
    { type: "toggle", id: "roll", label: "Keep turning the slice", value: true },
  ],
  init(s) { s.r = rng(7); s.B = blob(4); s.yaw = 0.55; s.pitch = 0.4; reset(s); },
  drag: turn,
  draw(g, s) {
    const { w, h } = g, n = s.n;
    if (n > 3 && s.roll && !still()) { s.u += g.dt / 5; if (s.u >= 1) { s.u = 0; s.from = s.to; s.to = slice(n, s.r); } s.dirty = true; }
    if (s.dirty) { // the slice: three perpendicular n-dimensional directions
      const k = s.u * s.u * (3 - 2 * s.u), F = []; for (let i = 0; i < 3; i++) F.push(square(s.from[i].map((x, j) => x + k * (s.to[i][j] - x)), ...F)); s.F = F; s.dirty = false;
      const u = Array(n); let lo = 99, hi = 0; s.val = s.B.dirs.map((d) => { let q = 0; for (let j = 0; j < n; j++) { const x = d[0] * F[0][j] + d[1] * F[1][j] + d[2] * F[2][j]; q += x ** 4; } const v = 12 + (4 * n - 16) * q; lo = Math.min(lo, v); hi = Math.max(hi, v); return v; });
      const d = s.B.dirs[17]; for (let j = 0; j < n; j++) u[j] = d[0] * F[0][j] + d[1] * F[1][j] + d[2] * F[2][j]; s.check = stiffness(s.S, u) - s.val[17]; s.lo = n === 3 ? 8 : lo; s.hi = n === 3 ? 32 / 3 : hi; const mid = (lo + hi) / 2;
      s.B.shape((_, i) => s.val[i] / mid, (r) => (r - 1) * 2.6);
    }
    if (!s.pointer.down && !still()) s.yaw += g.dt * 0.15;
    const scale = Math.min(w, h) * 0.3, cam = { cx: w / 2, cy: h / 2, scale, yaw: s.yaw, pitch: s.pitch }, V = g.view3(cam.cx, cam.cy, scale, s.yaw, s.pitch), S = s.S.map((v) => V(s.F.map((f) => dot(f, v) * 1.02))), o = V([0, 0, 0]);
    const spring = (p, k0) => { const X = (t) => g.lerp(o[0], p[0], t), Y = (t) => g.lerp(o[1], p[1], t), L = Math.hypot(p[0] - o[0], p[1] - o[1]) || 1, pts = [], m = 30; for (let i = Math.floor(k0 * m); i <= m; i++) { const t = i / m, k = i < m - 2 && i > k0 * m + 1 ? (i % 2 ? 4 : -4) : 0; pts.push([X(t) - ((p[1] - o[1]) / L) * k, Y(t) + ((p[0] - o[0]) / L) * k]); } const a = p[2] < 0 ? 0.35 : 0.75; g.line(pts, `rgba(243,236,223,${a})`, 1.2); g.dot(p[0], p[1], p[2] < 0 ? 3 : 4.5, `rgba(243,236,223,${a + 0.2})`); };
    const long = S.map((p, i) => [p, Math.hypot(...s.F.map((f) => dot(f, s.S[i]))) * 1.02]).filter((q) => q[1] > 1.12); // springs that reach out of the shape in this slice
    for (const [p] of long) if (p[2] < 0) spring(p, 0.3); s.B.draw(g, cam, { lines: n === 4 ? [] : [-0.7, -0.5, -0.3, -0.1, 0.1, 0.3, 0.5, 0.7] });
    for (const [p, L] of long) if (p[2] >= 0) spring(p, 1 / L);
    label(g, n === 3 ? "the full 3-D shape" : `a 3-D slice of ${n} dimensions`, w / 2, 24, { size: 14, align: "center" });
  },
  read: (s) => [["Neighbour springs", s.S.length], ["Softest here", s.lo.toFixed(3)], ["Stiffest here", s.hi.toFixed(3)], ["Anisotropy ratio", s.n === 4 ? "1 exactly" : (2 / (s.n - 2)).toFixed(3), s.n === 4 ? "still" : "moves"]],
  say: (s) => s.n === 4 ? "Four dimensions: 24 springs, and every direction is equally stiff. Turn the slice any way you like and it stays a perfect ball. No other member of the family does this." : s.n === 3 ? "Three dimensions: the crystal is soft along its axes (teal hollows) and stiff across them (amber). It has a grain, like wood." : `${s.n} dimensions: the bias has flipped. Now directions near an axis are the stiff ones, and the shape changes with every slice.`,
};
