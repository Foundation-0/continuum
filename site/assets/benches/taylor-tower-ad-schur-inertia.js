// Three-part numbers a + bε + cε² with ε³ = 0, run through f(x,y) = ax² + 2bxy + cy², give the exact height, slope and
// half the curvature. Beside it, the usual tiny-step estimate in ordinary 64-bit floating point.
import { beam, glide, sheet } from "./_g2.js";
export const add = (p, q) => p.map((x, i) => x + q[i]);
export const mul = ([a, b, c], [d, e, f]) => [a * d, a * e + b * d, a * f + b * e + c * d];
export const form = ([a, b, c]) => (x, y) => a * x * x + 2 * b * x * y + c * y * y;
export function jet([a, b, c], [x, y], [u, v]) { const X = [x, u, 0], Y = [y, v, 0], k = (n, p) => p.map((t) => n * t); return add(add(k(a, mul(X, X)), k(2 * b, mul(X, Y))), k(c, mul(Y, Y))); }
export const guess = (m, [x, y], [u, v], h) => { const f = form(m); return (f(x + h * u, y + h * v) - 2 * f(x, y) + f(x - h * u, y - h * v)) / (h * h); };
const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a)), DIRS = []; for (let u = -5; u <= 5; u++) for (let v = 0; v <= 5; v++) if (gcd(u, v) === 1 && (v || u > 0)) DIRS.push([u, v]); DIRS.sort((p, q) => Math.atan2(p[1], p[0]) - Math.atan2(q[1], q[0]));
const SURF = { saddle: [3, 5, 7], bowl: [4, 2, 3], valley: [1, 2, 4] }, AT = [0.3, 0.4], idx = ([u, v]) => { if (v < 0 || (!v && u < 0)) [u, v] = [-u, -v]; const d = gcd(u, v); return DIRS.findIndex((p) => p[0] === u / d && p[1] === v / d); }, minus = (x) => String(x).replace("-", "−");
const steep = (s) => { const [a, b] = SURF[s.kind]; s.set("dir", idx([-b, a])); };

export default {
  live: true,
  controls: [
    { id: "kind", type: "choice", label: "Surface", value: "saddle", options: [["saddle", "Saddle"], ["bowl", "Bowl"], ["valley", "Flat valley"]] },
    { id: "dir", label: "Direction", min: 0, max: DIRS.length - 1, step: 1, value: idx([1, 1]), fmt: (v) => `(${DIRS[Math.round(v)].map(minus).join(", ")})` },
    { type: "button", label: "Direction the test points to", act: steep },
    { id: "k", label: "Tiny step", min: 5, max: 8.7, step: 0.02, value: 7.7, fmt: (v) => (10 ** -v).toPrecision(2) },
  ],
  init(s) { s.yaw = 0.5; s.m = [...SURF[s.kind]]; s.ang = 0.6; s.acc = 0; },
  drag(s, g, dx) { s.acc -= dx * 0.12; const n = Math.trunc(s.acc); if (n) { s.acc -= n; s.set("dir", (((s.dir + n) % DIRS.length) + DIRS.length) % DIRS.length); } },
  draw(g, s) {
    const { w, h } = g, wide = w > 560, d = DIRS[Math.round(s.dir)], M = SURF[s.kind], J = jet(M, AT, d), curve = 2 * J[2]; s.m = s.m.map((x, i) => glide(x, M[i], g.dt, 5)); s.ang = glide(s.ang, Math.atan2(d[1], d[0]), g.dt, 9);
    const f = form(s.m), sc = 0.72 / Math.max(6, (s.m[0] + s.m[2] + 2 * Math.abs(s.m[1])) * 0.62), Z = (x, y) => f(x, y) * sc, V = g.view3(wide ? w * 0.31 : w / 2, wide ? h * 0.56 : h * 0.39, wide ? Math.min(w * 0.2, h * 0.29) : Math.min(w * 0.3, h * 0.165), 0.55 + 0.35 * Math.sin(g.t * 0.22), 0.52);
    sheet(g, V, Z, 14, 0.55); const c = [Math.cos(s.ang), Math.sin(s.ang)], on = (t) => [AT[0] + c[0] * t, AT[1] + c[1] * t], ts = Array.from({ length: 61 }, (_, i) => (i - 30) / 24).filter((t) => on(t).every((q) => Math.abs(q) <= 1.02)), slice = ts.map((t) => { const [x, y] = on(t); return V([x, Z(x, y), y]); }), u = jet(s.m, AT, c);
    g.line(ts.filter((t) => Math.abs(t) < 0.75).map((t) => { const [x, y] = on(t); return V([x, (u[0] + u[1] * t) * sc, y]); }), g.phase(0.5), 2.2); for (let i = 1; i < slice.length; i++) beam(g, slice[i - 1], slice[i], 0.75, 0.35, 12); g.line(slice, g.phase(0.75), 2.6); const o = V([AT[0], Z(...AT), AT[1]]); g.glow(...o.slice(0, 2), 26, 0.02, 1); g.dot(o[0], o[1], 5.5, g.ink);
    const cols = wide ? [w * 0.1, w * 0.31, w * 0.52] : [w * 0.17, w * 0.5, w * 0.83], fmt = (x) => minus(+x.toFixed(2)); [["height", fmt(J[0]), 0.02], [wide ? "slope, next to ε" : "slope, ε", fmt(J[1]), 0.5], [wide ? "bend, next to ε²" : "bend, ε²", fmt(J[2]), 0.75]].forEach(([t, v, hue], i) => { g.text(v, cols[i], 34, { size: wide ? 26 : 22, align: "center", color: g.phase(hue), mono: true }); g.text(t, cols[i], 54, { size: 13, align: "center" }); if (i) g.text("+", (cols[i] + cols[i - 1]) / 2, 34, { size: 20, align: "center" }); });
    const big = Math.max(12, Math.abs(curve) * 0.9), F = wide ? g.frame(w * 0.68, h * 0.24, w * 0.29, h * 0.52, [5, 8.7], [curve - big, curve + big]) : g.frame(16, h * 0.68, w - 32, h * 0.2, [5, 8.7], [curve - big, curve + big]), key = `${s.kind}${s.dir}`;
    if (s.key !== key) { s.key = key; s.est = Array.from({ length: 420 }, (_, i) => { const k = 5 + (i * 3.7) / 419; return [k, guess(M, AT, d, 10 ** -k)]; }); }
    g.axes(F); for (const [k, e] of s.est) { const out = Math.abs(e - curve) > big; g.dot(F.X(k), out ? (e > curve ? F.y : F.y + F.h) : F.Y(e), 1.5, g.phase(0.25, out ? 0.4 : 0.95)); } g.line([[F.x, F.Y(curve)], [F.x + F.w, F.Y(curve)]], g.phase(0.75), 2);
    const e = guess(M, AT, d, 10 ** -s.k), ey = g.clamp(F.Y(e), F.y, F.y + F.h); g.dash([F.X(s.k), F.y], [F.X(s.k), F.y + F.h], g.dim); g.glow(F.X(s.k), ey, 18, 0.25, 1); g.dot(F.X(s.k), ey, 4.5, g.ink); s.e = e; s.curve = curve;
    g.text("curvature", F.x, F.y - (wide ? 30 : 10), { size: 14, color: g.ink }); g.text(wide ? "teal: exact, pink: small steps" : "teal exact, pink small steps", wide ? F.x : F.x + F.w, F.y - 10, { size: 13, align: wide ? "left" : "right" }); g.text("step 0.00001", F.x, F.y + F.h + 18, { size: 13 }); g.text("0.000000002", F.x + F.w, F.y + F.h + 18, { size: 13, align: "right" });
  },
  read: (s) => { const [a, b, c] = SURF[s.kind], q = a * c - b * b; return [["Test value ac − b²", minus(q), q < 0 ? "moves" : "still"], ["Exact curvature", minus(s.curve)], ["Tiny-step estimate", Number.isFinite(s.e) ? minus(+s.e.toPrecision(6)) : "none"]]; },
  say: (s) => { const off = Math.abs(s.e - s.curve), bend = s.curve > 1e-9 ? "bends up" : s.curve < -1e-9 ? "bends down" : "is perfectly straight"; return `Along this direction the surface ${bend}. ${off > 0.5 ? "The tiny-step estimate is lost in rounding noise, while the three-part number stays exact." : "At this step size the estimate looks fine. Make the step smaller and watch it fall apart."}${s.kind === "saddle" ? (s.curve > 0 ? " The test value is negative, so some other direction must bend down." : "") : s.kind === "bowl" ? " No direction bends down here, because the test value is positive." : " The test value is zero, so one direction is flat."}`; },
};
