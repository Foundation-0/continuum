// Four fixed charges at the corners of a pyramid, three of strength 1 and the apex of strength q. Balance points are
// found by solving for zero force; at each one the spread of the pushes is three shares a + b + c = 1, drawn as E = ab + bc + ca, F = abc.
import { TAU, turn, still, label } from "./_g3.js";
import { rng } from "../math.js";

export const TOP = Math.SQRT2, SITES = [[0, TOP, 0], ...[0, 1, 2].map((k) => [Math.sin((k * TAU) / 3), 0, Math.cos((k * TAU) / 3)])];
const diff = (x, s) => [x[0] - s[0], x[1] - s[1], x[2] - s[2]];
export function push(x, q) { const f = [0, 0, 0]; SITES.forEach((s, i) => { const d = diff(x, s), r = Math.hypot(...d), k = (i ? 1 : q) / r ** 3; for (let a = 0; a < 3; a++) f[a] += k * d[a]; }); return f; }
export function spread(x, q) { // Σ strength/r³ · u uᵀ, scaled to trace one: returns the matrix and its three shares
  const G = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]; let t = 0; SITES.forEach((s, i) => { const d = diff(x, s), r = Math.hypot(...d), k = (i ? 1 : q) / r ** 3; t += k; for (let a = 0; a < 3; a++) for (let b = 0; b < 3; b++) G[a][b] += (k * d[a] * d[b]) / (r * r); }); for (const r of G) for (let b = 0; b < 3; b++) r[b] /= t;
  const E = G[0][0] * G[1][1] + G[1][1] * G[2][2] + G[0][0] * G[2][2] - G[0][1] ** 2 - G[1][2] ** 2 - G[0][2] ** 2, det = (A) => A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1]) - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0]) + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]);
  return { G, t, E, F: det(G) }; }
export const kindLine = (E, F) => 27 * F - 9 * E + 2; // below zero: one falling direction; above: two
export const edge = (E) => { const r = Math.sqrt(Math.max(0, 1 - 3 * E)); return [Math.max(0, 1 - 3 * r * r - 2 * r ** 3) / 27, (1 - 3 * r * r + 2 * r ** 3) / 27]; };
export function balancePoints(q) { // Newton's method from a net of starting points inside the pyramid
  if (Math.abs(q - 1) < 1e-9) return [[0, TOP / 4, 0]]; const out = [];
  for (let h = 0.02; h < 1; h += 0.07) for (let ring = 0; ring < 4; ring++) for (let k = 0; k < (ring ? 6 : 1); k++) {
    const a = (k * TAU) / 6, r = ring * 0.28 * (1 - h); let x = [r * Math.sin(a), h * TOP, r * Math.cos(a)];
    for (let it = 0; it < 40; it++) { const f = push(x, q), { G, t } = spread(x, q), J = G.map((R, i) => R.map((v, j) => t * ((i === j) - 3 * v))), D = J[0][0] * (J[1][1] * J[2][2] - J[1][2] ** 2) - J[0][1] * (J[1][0] * J[2][2] - J[1][2] * J[2][0]) + J[0][2] * (J[1][0] * J[2][1] - J[1][1] * J[2][0]); if (Math.abs(D) < 1e-14) break;
      const c = (i, j) => J[(i + 1) % 3][(j + 1) % 3] * J[(i + 2) % 3][(j + 2) % 3] - J[(i + 1) % 3][(j + 2) % 3] * J[(i + 2) % 3][(j + 1) % 3], d = [0, 1, 2].map((i) => -(c(0, i) * f[0] + c(1, i) * f[1] + c(2, i) * f[2]) / D), L = Math.hypot(...d), m = L > 0.12 ? 0.12 / L : 1; x = x.map((v, i) => v + m * d[i]); if (L < 1e-13) break; }
    if (Math.hypot(...push(x, q)) < 1e-9 && x[1] > -1e-6 && x[1] < TOP && !out.some((p) => Math.hypot(...diff(p, x)) < 1e-5)) out.push(x); }
  return out; }
const HUE = (D) => (Math.abs(D) < 1e-6 ? 0.25 : D < 0 ? 0.75 : 0);
function spawn(p) { const u = Math.random() ** 0.5, a = Math.random() * TAU, h = Math.random(); p.x = [u * Math.sin(a) * 0.62 * (1 - h * 0.7), h * TOP * 0.9, u * Math.cos(a) * 0.62 * (1 - h * 0.7)]; p.age = 0; p.life = 1.5 + 2.5 * Math.random(); p.tail = []; return p; }

export default {
  live: true,
  controls: [
    { id: "q", label: "Strength of the top charge", min: 0.2, max: 2, step: 0.01, value: 0.7, fmt: (v) => v.toFixed(2) },
    { type: "button", label: "Weaker, 0.7", act: (s) => { s.goal = 0.7; } }, { type: "button", label: "Exactly equal", act: (s) => { s.goal = 1; } }, { type: "button", label: "Stronger, 1.5", act: (s) => { s.goal = 1.5; } },
  ],
  init(s) { s.yaw = 0.35; s.pitch = 0.2; s.dust = Array.from({ length: 300 }, () => spawn({})); s.dust.forEach((p) => { p.age = Math.random() * p.life; }); const r = rng(4); s.mix = Array.from({ length: 1500 }, () => { const a = -Math.log(1 - r()), b = -Math.log(1 - r()), c = -Math.log(1 - r()), t = a + b + c; return [(a * b + b * c + c * a) / t ** 2, (a * b * c) / t ** 3]; }); },
  drag: turn,
  draw(g, s) {
    const { w, h, ctx } = g, wide = w > 540, sc = wide ? Math.min(w * 0.24, h * 0.36) : Math.min(w * 0.29, h * 0.2), cx = wide ? w * 0.29 : w / 2, cy = wide ? h * 0.71 : h * 0.42;
    if (s.goal != null) { const d = s.goal - s.q, v = still() || Math.abs(d) < 0.006 ? s.goal : +(s.q + d * Math.min(1, g.dt * 3)).toFixed(4); if (v === s.goal) s.goal = null; s.q = v; queueMicrotask(() => s.set("q", v)); }
    if (s.for !== s.q) { s.for = s.q; s.P = balancePoints(s.q).map((x) => { const { E, F } = spread(x, s.q); return { x, E, F, D: Math.abs(s.q - 1) < 1e-9 ? 0 : kindLine(E, F) }; }); }
    if (!s.pointer.down && !still()) s.yaw += g.dt * 0.12; const V = g.view3(cx, cy, sc, s.yaw, s.pitch, 7), C = SITES.map(V);
    for (let i = 0; i < 4; i++) for (let j = i + 1; j < 4; j++) g.line([C[i], C[j]], "rgba(200,190,215,.4)", 1.2);
    for (const p of s.dust) { p.age += g.dt; if (p.age > p.life || Math.hypot(...p.x) > 3.2) spawn(p); const f = push(p.x, s.q), L = Math.hypot(...f), v = 0.55 * Math.tanh(L * 0.7) / (L || 1); if (!still()) p.x = p.x.map((x, i) => x + f[i] * v * g.dt); p.tail.push(p.x); if (p.tail.length > 30) p.tail.shift(); const a = Math.min(1, p.age * 2, (p.life - p.age) * 2); if (p.tail.length > 1) g.line(p.tail.map(V), `rgba(243,236,223,${0.42 * Math.max(0, a)})`, 1); }
    C.forEach((p, i) => { const k = i ? 1 : s.q; g.glow(p[0], p[1], 20 + 24 * Math.cbrt(k), 0.45, 0.95); g.dot(p[0], p[1], 3 + 4 * Math.cbrt(k), g.ink); }); g.text(`strength ${s.q.toFixed(2)}`, C[0][0] + 20, C[0][1] + 4, { size: 14, color: g.ink });
    for (const b of s.P) { const p = V(b.x), hue = HUE(b.D); g.glow(p[0], p[1], 24, hue, 1); g.ring(p[0], p[1], 7 + Math.sin(g.t * 4), g.phase(hue), 2); g.dot(p[0], p[1], 2.5, g.ink); }
    // The horn: every possible mixture (a, b, c) lands inside it.
    const f = g.frame(wide ? w * 0.6 : 30, wide ? h * 0.22 : h * 0.62, wide ? w * 0.36 : w - 56, wide ? h * 0.56 : h * 0.27, [0, 1 / 3], [0, 1 / 27]), hi = [], lo = []; for (let i = 0; i <= 90; i++) { const E = ((1 - (1 - i / 90) ** 2) / 3), [a, b] = edge(E); lo.push([f.X(E), f.Y(a)]); hi.push([f.X(E), f.Y(b)]); }
    g.fill([...lo, ...hi.slice().reverse()], "rgba(176,168,200,.1)"); for (const [E, F] of s.mix) { ctx.fillStyle = g.phase(kindLine(E, F) < 0 ? 0.75 : 0, 0.5); ctx.fillRect(f.X(E) - 0.7, f.Y(F) - 0.7, 1.5, 1.5); }
    g.line(lo, g.ink, 1.5); g.line(hi, g.ink, 1.5); g.line([[f.X(2 / 9), f.Y(0)], [f.X(1 / 3), f.Y(1 / 27)]], g.phase(0.25), 1.5);
    for (const b of s.P) { g.glow(f.X(b.E), f.Y(b.F), 20, HUE(b.D), 1); g.ring(f.X(b.E), f.Y(b.F), 6, g.phase(HUE(b.D)), 2); }
    label(g, "one way to fall", f.x + 2, f.y + (wide ? 24 : 14), { size: 14, color: g.phase(0.75) }); label(g, "two ways to fall", f.x + 2, f.y + (wide ? 46 : 33), { size: 14, color: g.phase(0) }); g.text("sum of products in pairs", f.x + f.w, f.y + f.h + 20, { size: 13, align: "right" }); if (wide) g.text("product of all three shares", f.x, f.y - 12, { size: 13 });
  },
  read: (s) => { const n = s.P.length, one = s.P.filter((p) => p.D < -1e-6).length, two = s.P.filter((p) => p.D > 1e-6).length; return [["Balance points", n, n === 1 ? "still" : "moves"], ["With one way to fall", one], ["With two ways to fall", two], ["Top charge", s.q.toFixed(2)]]; },
  say: (s) => s.q === 1 ? "All four charges are equal, and every balance point has merged into one at the exact centre. In the horn it sits at the very tip." : s.q < 1 ? `Five places where the pushes cancel. The drifting specks show why none is a resting place: each one has a way to fall. Two sit on the line up to the weaker charge, so in the horn they ride its edge.` : `The top charge is now the strongest, and two of the five balance points have met and vanished. Three remain, and a speck near any of them still slides away.`,
};
