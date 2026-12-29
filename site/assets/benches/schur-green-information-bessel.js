// G = [[2/3,1/3],[1/3,2/3]], a visible setting v and an energy budget H. The slack s = H - vᵀG⁻¹v decides at the
// same moment whether [[G,v],[vᵀ,H]] and G - vvᵀ/H are possible. Each is drawn with radii √(eigenvalue).
import { eigSym } from "./_g2.js";
export const G = [[2 / 3, 1 / 3], [1 / 3, 2 / 3]], energy = ([x, y]) => 2 * x * x - 2 * x * y + 2 * y * y;
export const slack = (v, H) => H - energy(v);
export const bordered = ([x, y], H) => [[...G[0], x], [...G[1], y], [x, y, H]];
export const pivot = ([x, y], H) => [[G[0][0] - (x * x) / H, G[0][1] - (x * y) / H], [G[1][0] - (x * y) / H, G[1][1] - (y * y) / H]];
export const det2 = (m) => m[0][0] * m[1][1] - m[0][1] * m[1][0];
export const det3 = (m) => m[0][0] * det2([[m[1][1], m[1][2]], [m[2][1], m[2][2]]]) - m[0][1] * det2([[m[1][0], m[1][2]], [m[2][0], m[2][2]]]) + m[0][2] * det2([[m[1][0], m[1][1]], [m[2][0], m[2][1]]]);
const SPAN = 1.32, edge = (s, k) => { const e = energy(s.v) || 1, q = Math.sqrt((s.H * k) / e), v = energy(s.v) ? s.v : [0.5, 0]; s.v = v.map((x) => x * q); }, tiny = (x) => Math.abs(x) < 0.004;
const aim = (s) => { const { x, y } = s.pointer, a = s.arena; if (!a) return; let v = [(x - a.x) / a.k, (a.y - y) / a.k].map((q) => Math.max(-SPAN, Math.min(SPAN, q))); const e = energy(v); if (e && Math.abs(Math.sqrt(s.H / e) - 1) < 0.03) v = v.map((q) => q * Math.sqrt(s.H / e)); s.v = v; };

export default {
  live: true, touch: "none",
  controls: [
    { id: "H", label: "Energy budget", min: 0.2, max: 1.5, step: 0.01, value: 1, fmt: (v) => v.toFixed(2) },
    { type: "button", label: "Inside the budget", act: (s) => edge(s, 0.4) }, { type: "button", label: "Exactly on the edge", act: (s) => edge(s, 1) }, { type: "button", label: "Over budget", act: (s) => edge(s, 1.5) },
  ],
  init(s) { s.v = [0.62, 0.1]; s.yaw = 0.4; },
  down(s, g) { s.hold = s.pointer.x < s.arena.w && s.pointer.y < s.arena.h; if (s.hold) aim(s); }, drag(s, g, dx) { if (s.hold) aim(s); else s.yaw += dx * 0.01; },
  draw(g, s) {
    const { w, h, ctx } = g, wide = w > 560, a = wide ? { w: w * 0.6, h } : { w, h: h * 0.58 }; a.x = a.w / 2; a.y = a.h / 2; a.k = (Math.min(a.w, a.h) / 2 - 16) / SPAN; s.arena = a;
    const S = slack(s.v, s.H), z = tiny(S), bad = S < 0 && !z, hue = bad ? 0.25 : 0.02, el = (H) => Array.from({ length: 73 }, (_, i) => { const t = (i * Math.PI) / 36, p = Math.sqrt(H) * Math.cos(t), q = Math.sqrt(H / 3) * Math.sin(t), r = Math.SQRT1_2; return [a.x + (p - q) * r * a.k, a.y - (p + q) * r * a.k]; });
    ctx.save(); ctx.beginPath(); ctx.rect(0, 0, a.w, a.h); ctx.clip();
    for (let k = 1; k <= 26; k++) { const H = k * 0.1; g.line(el(H), H < s.H ? g.phase(0.02, 0.1 + 0.28 * (H / s.H) ** 2) : "rgba(180,170,215,.1)", 1); }
    g.fill(el(s.H), g.phase(0.02, 0.08)); g.line(el(s.H), g.phase(0.02), 2.6); const tip = [a.x + s.v[0] * a.k, a.y - s.v[1] * a.k];
    g.line(el(Math.max(1e-4, energy(s.v))), g.phase(hue, 0.8), 1.4); g.glow(...tip, z ? 60 : 38, hue, 1); g.arrow(a.x, a.y, ...tip, g.ink, 3, 13); g.dot(a.x, a.y, 3, g.dim); ctx.restore();
    g.text("edge of the budget", a.x, Math.max(18, el(s.H).reduce((m, p) => Math.min(m, p[1]), 1e9) - 10), { size: 14, align: "center", color: g.phase(0.02) });
    const box = wide ? [[w * 0.8, h * 0.22, Math.min(w * 0.17, h * 0.17)], [w * 0.8, h * 0.71, Math.min(w * 0.17, h * 0.17)]] : [[w * 0.26, h * 0.74, Math.min(w * 0.19, h * 0.14)], [w * 0.75, h * 0.74, Math.min(w * 0.19, h * 0.14)]], ink = bad ? 0.25 : 0.75;
    s.yaw += g.dt * 0.35; const E = eigSym(bordered(s.v, s.H)), V = g.view3(box[0][0], box[0][1], box[0][2], s.yaw, 0.35), at = (u) => V([0, 1, 2].map((i) => E.reduce((q, e, k) => q + e.vector[i] * Math.sqrt(Math.max(0, z && !k ? 0 : e.value)) * u[k], 0)));
    for (let j = 0; j < 14; j++) { const t = (j * Math.PI) / 14, ring = [], lat = []; for (let i = 0; i <= 40; i++) { const p = (i * Math.PI) / 20, c = Math.cos(p), d = Math.sin(p); ring.push(at([c, d * Math.cos(t), d * Math.sin(t)])); const q = Math.sin(t); lat.push(at([Math.cos(t), q * c, q * d])); } g.line(ring, g.phase(ink, 0.45), 0.9); g.line(lat, g.phase(ink, 0.3), 0.8); }
    const spike = (P, e) => { const L = Math.sqrt(-e.value) * 1.6; g.dash(P(e.vector.map((x) => -x * L)), P(e.vector.map((x) => x * L)), g.phase(0.25), 2); }; if (bad) spike((p) => V(p), E[0]);
    if (z) { const n = E[0].vector; g.line([V(n.map((x) => -x)), V(n)], g.ink, 2); }
    const [cx, cy, k] = box[1], F = eigSym(pivot(s.v, s.H)), Q = (p) => [cx + p[0] * k, cy - p[1] * k], oval = Array.from({ length: 61 }, (_, i) => { const t = (i * Math.PI) / 30; return Q([0, 1].map((j) => F[0].vector[j] * Math.sqrt(Math.max(0, z ? 0 : F[0].value)) * Math.cos(t) + F[1].vector[j] * Math.sqrt(Math.max(0, F[1].value)) * Math.sin(t))); });
    g.fill(oval, g.phase(ink, 0.22)); g.line(oval, g.phase(ink), 2); if (bad) spike(Q, F[0]);
    const state = z ? "just went flat" : bad ? "cannot exist" : "can exist"; box.forEach(([x, y, r], i) => { const ty = wide ? (i ? h - 32 : h / 2 - 30) : h - 28; g.text(["First table", "Second table"][i], x, ty, { align: "center", color: g.ink, size: 15 }); g.text(state, x, ty + 19, { align: "center", color: z ? g.ink : g.phase(ink) }); });
  },
  read: (s) => { const S = slack(s.v, s.H), t = tiny(S) ? 0 : S; return [["Energy used", energy(s.v).toFixed(3)], ["Left over", t.toFixed(3), t < 0 ? "moves" : "still"], ["First determinant", (t / 3).toFixed(3)], ["Second determinant", (t / (3 * s.H)).toFixed(3)]]; },
  say: (s) => { const S = slack(s.v, s.H); return tiny(S) ? "Nothing is left over. Two different tables of numbers go flat at the same instant." : S < 0 ? "You have spent more than the budget. Both tables now need a length whose square is negative, so neither can exist." : `There is ${S.toFixed(2)} left over, so both tables describe a real shape. Drag the arrow to the bright edge and watch the two shapes.`; },
};
