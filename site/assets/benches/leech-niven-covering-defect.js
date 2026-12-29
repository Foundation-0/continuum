// The sky seen from one direction in 24 dimensions: every one of the 98,280 forward-facing
// shell vectors is placed at its true angle from the view direction. All of them are recomputed on each move.
import { leechHalf, project, plane23, sheet, pace, unit, square, dot, ease, still, label, DEG } from "./_g3.js";
import { phaseRGB } from "../color.js";

export const LIMIT = Math.acos(Math.sqrt(3 / 8)), N = 98280;
const [P23, Q23] = plane23(1, 5), e = (i) => Array.from({ length: 24 }, (_, k) => +(k === i));
export const DEEP = e(23), LONELY = unit(Array.from({ length: 24 }, (_, k) => (k === 23 ? 5 : 1)));
// Nearest angle (radians) to a unit direction, and how many vectors share it.
export function nearest(x, X = new Float64Array(N)) {
  project(leechHalf(), x, X); let m = 0; for (let i = 0; i < N; i++) { const a = Math.abs(X[i]); if (a > m) m = a; }
  let c = 0; for (let i = 0; i < N; i++) if (Math.abs(X[i]) > m - 1e-6) c++;
  return { angle: Math.acos(Math.min(1, m / Math.sqrt(32))), count: c, top: m };
}
// One step away from the crowd: a push from the arrows close to being nearest.
export function flee(x, X, top, sharp, step) {
  const H = leechHalf(), p = new Float64Array(24); let W = 0;
  for (let i = 0; i < N; i++) { const a = Math.abs(X[i]), d = (a - top) * sharp; if (d < -12) continue; const w = Math.exp(d), s = X[i] < 0 ? -w : w; W += w; for (let k = 0; k < 24; k++) p[k] += s * H[24 * i + k]; }
  return unit(x.map((v, k) => v - (step * p[k]) / W));
}
const HUE = Array.from({ length: 91 }, (_, a) => phaseRGB(0.78 * Math.max(0, (a - 38) / 52)).map((c) => c / 255));
const ACOS = Float32Array.from({ length: 4098 }, (_, i) => Math.acos(Math.min(1, i / 4096)) * DEG), angle = (c) => { const x = c * 4096, i = x | 0; return ACOS[i] + (x - i) * (ACOS[i + 1] - ACOS[i]); }; // quick arccosine for the far crowd
const random24 = () => unit(Array.from({ length: 24 }, () => Math.random() + Math.random() + Math.random() - 1.5));
function go(s, x, p, q) { s.climb = 0; s.from = [s.x, s.p, s.q]; s.to = [x, p, q]; s.u = still() ? 1 : 0; if (still()) settle(s); }
function settle(s) { [s.x, s.p, s.q] = s.to; s.to = null; s.moved = true; }

export default {
  live: true,
  controls: [
    { type: "button", label: "The obvious hole, 45°", act: (s) => go(s, DEEP, P23, Q23) },
    { type: "button", label: "The loneliest direction", act: (s) => go(s, LONELY, P23, Q23) },
    { type: "button", label: "Random direction", act: (s) => { const x = random24(), p = square(random24(), x); go(s, x, p, square(random24(), x, p)); } },
    { type: "button", label: "Flee the nearest arrows", act: (s) => { s.to = null; s.climb = 1; } },
  ],
  init(s) { leechHalf(); s.x = LONELY; s.p = P23; s.q = Q23; if (!still()) { s.x = unit(P23.map((v, i) => v + 0.8 * Q23[i] + 0.35 * ((i * 7) % 5 - 2) + 0.2)); s.p = square(P23, s.x); s.q = square(Q23, s.x, s.p); go(s, LONELY, P23, Q23); s.u = -0.35; } s.X = new Float64Array(N); s.A = new Float64Array(N); s.B = new Float64Array(N); s.sky = sheet(); s.pace = pace(1.5, 0.9); s.moved = true; s.near = { angle: LIMIT, count: 552 }; },
  resize(s) { s.moved = true; },
  drag(s, g, dx, dy) { // the sky follows the finger, so the view direction turns the other way
    const R = Math.min(g.w, g.h) * 0.47, L = Math.hypot(dx, dy); if (!L) return; s.to = null; s.climb = 0; const a = Math.min(0.3, (L / R) * (Math.PI / 2)), n = s.p.map((v, i) => (v * dx + s.q[i] * dy) / L), x = s.x;
    const c = Math.cos(a), k = Math.sin(a), m = n.map((v, i) => c * v + k * x[i]), P = dot(s.p, n), Q = dot(s.q, n); s.x = unit(x.map((v, i) => c * v - k * n[i]));
    s.p = square(s.p.map((v, i) => v + P * (m[i] - n[i])), s.x); s.q = square(s.q.map((v, i) => v + Q * (m[i] - n[i])), s.x, s.p); s.moved = true; },
  draw(g, s) {
    const { w, h } = g, R = Math.min(w, h) * 0.47, cx = w / 2, cy = h / 2, ppx = s.pace.k, H = leechHalf();
    if (s.to) { s.u = Math.min(1, s.u + g.dt / 2.6); const t = ease(Math.max(0, s.u)), [x0, p0, q0] = s.from, [x1, p1, q1] = s.to, mix = (a, b) => a.map((v, i) => v + t * (b[i] - v)), x = unit(mix(x0, x1)), p = square(mix(p0, p1), x); s.x = x; s.p = p; s.q = square(mix(q0, q1), x, p); s.moved = true; if (s.u >= 1) settle(s); }
    if (s.climb) { const k = s.climb++; s.x = flee(s.x, s.X, s.near.top ?? 4, 3 * 1.035 ** k, 0.018 * 0.975 ** k); s.p = square(s.p, s.x); s.q = square(s.q, s.x, s.p); s.moved = true; if (k > 170) s.climb = 0; }
    if (s.moved) {
      s.moved = false; s.pace.time(() => { s.near = nearest(s.x, s.X); project(H, s.p, s.A); project(H, s.q, s.B);
      const S = s.sky.size(2 * R * ppx, 2 * R * ppx), r0 = R * ppx, cut = s.near.top - 1e-6, q = 1 / Math.sqrt(32); const at = new Map(); S.dark(); s.touch = []; s.close = [];
      for (let i = 0; i < N; i++) {
        let X = s.X[i], a = s.A[i], b = s.B[i]; if (X < 0) { X = -X; a = -a; b = -b; }
        const near = X > cut - 0.35, ang = near ? Math.acos(Math.min(1, X * q)) * DEG : angle(X * q), l = Math.sqrt(a * a + b * b) || 1, r = (ang / 90) * r0 * 0.985, c = HUE[ang | 0], nearby = Math.max(0, 80 - ang) / 30, k = 0.16 + 1.3 * nearby * nearby * nearby;
        if (at.size < 9) { const L = Math.round(X * 1e6); at.set(L, (at.get(L) || 0) + 1); }
        const px = r0 + (r * a) / l, py = r0 + (r * b) / l; if (ang > 78) S.speck(px, py, c, k); else S.add(px, py, c[0] * k, c[1] * k, c[2] * k);
        if (X > cut) s.touch.push([px / r0, py / r0]); else if (X > cut - 0.35 && s.close.length < 160) s.close.push([px / r0, py / r0]);
      } S.develop(1.5); s.rings = at.size < 9 ? [...at].map(([L, c]) => [Math.acos((L / 1e6) * q) * DEG, L ? c : 2 * c]) : []; });
    }
    g.ctx.drawImage(s.sky.c, cx - R, cy - R, 2 * R, 2 * R);
    const deg = s.near.angle * DEG, r = (deg / 90) * R * 0.985, lim = (LIMIT * DEG / 90) * R * 0.985, at = ([x, y]) => [cx - R + x * R, cy - R + y * R];
    for (const p of s.close) g.glow(...at(p), 5, 0, 0.35);
    g.ctx.save(); g.ctx.setLineDash([4, 6]); g.ring(cx, cy, lim, g.ink, 1); g.ctx.restore();
    if (s.near.count <= 60) for (const p of s.touch) g.line([[cx, cy], at(p)], g.phase(0, 0.3), 1);
    for (const p of s.touch.slice(0, 600)) g.glow(...at(p), s.near.count > 60 ? 8 : 15, 0.02, s.near.count > 60 ? 0.45 : 0.95);
    if (r > 40) { g.line([[cx, cy], [cx + r, cy]], g.dim, 1); g.text(`${deg.toFixed(2)}°`, cx + r / 2, cy - 8, { size: Math.max(15, Math.min(24, R * 0.1)), color: g.ink, align: "center", mono: true }); }
    for (const [a, c] of s.rings) if (a > 1) label(g, c.toLocaleString("en"), cx, cy - (a / 90) * R * 0.985 + 16, { size: 13, align: "center", color: g.ink });
    g.dot(cx, cy, 3.5, g.ink); g.text("your direction", cx, cy + 24, { size: 13, align: "center" });
  },
  read: (s) => [["Nearest arrow", `${(s.near.angle * DEG).toFixed(3)}°`, Math.abs(s.near.angle - LIMIT) < 1e-6 ? "still" : ""], ["Arrows at that distance", s.near.count.toLocaleString("en")], ["Farthest possible", "52.239°"], ["Arrows checked", "196,560"]],
  say(s) { const d = s.near.angle * DEG;
    if (Math.abs(d - LIMIT * DEG) < 1e-4) return `This is the loneliest direction in 24 dimensions. ${s.near.count} arrows stand exactly on the dashed circle and none are inside. Each ring is a crowd at one exact distance. Drag the sky and try to beat it.`;
    if (Math.abs(d - 45) < 1e-4) return "The obvious empty spot. Its 46 nearest arrows are 45° away, well inside the dashed circle, so it is not the emptiest.";
    if (s.climb) return "Edging away from whichever arrows are closest. The dark patch grows, but the dashed circle is as far as it can ever go.";
    return `Some arrow is only ${d.toFixed(1)}° from where you point. Wherever you turn, at least one always sits on or inside the dashed circle.`; },
};
