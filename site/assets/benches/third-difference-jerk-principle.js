// Smooth eleven readings y by minimising Σ(x−y)² + λ Σ(Δᵏx)²: solve (I + λDᵀD)x = y.
// k = 1, 2, 3 charge for speed, acceleration and jerk, with λ = 16, 4, 1 (matched strength).
import { solve } from "./_g5.js";
export const LAMBDA = [0, 16, 4, 1], ROW = [[], [-1, 1], [1, -2, 1], [-1, 3, -3, 1]];
export function smooth(y, k, lam = LAMBDA[k]) {
  const n = y.length, A = y.map((_, i) => y.map((_, j) => +(i === j)));
  for (let r = 0; r + k < n; r++) ROW[k].forEach((a, i) => ROW[k].forEach((b, j) => { A[r + i][r + j] += lam * a * b; }));
  return solve(A, y);
}
export const truth = (a) => Array.from({ length: 11 }, (_, t) => a * t * t + t / 2 + 3);
export const miss = (x, q) => x.reduce((t, v, i) => t + (v - q[i]) ** 2, 0);

const NAME = ["", "Speed", "Acceleration", "Jerk"], HUE = [0, 0.27, 0.03, 0.75];
const work = (s) => { s.q = truth(s.a); s.y = s.q.map((v, i) => v + (s.noise ? 2 * (i % 2 ? -1 : 1) * (1 + s.a / 4) * 0.8 : 0) + s.push[i]); s.fit = [null, 1, 2, 3].map((k) => k && smooth(s.y, k)); s.err = s.fit.map((x) => x && miss(x, s.q)); };
const clear = (s) => { s.push = Array(11).fill(0); work(s); };
const boxes = (g, s) => { const m = g.w < 480 ? 16 : 34, lo = Math.min(0, ...s.q), hi = Math.max(12, ...s.q), pad = (hi - lo) * 0.14; return [g.frame(m, 18, g.w - 2 * m, g.h * 0.56 - 18, [0, 10], [lo - pad, hi + pad]), g.h * 0.64]; };
const reach = (g, s) => { const [f] = boxes(g, s); return [Math.round(g.clamp(f.invX(s.pointer.x), 0, 10)), f.invY(s.pointer.y)]; };
export default {
  live: true, touch: "none",
  controls: [
    { id: "a", label: "How sharply the arc bends", min: -3, max: 3, step: 0.05, value: 1, act: work },
    { id: "noise", type: "toggle", label: "Add a fast jitter", value: false, act: work },
    { type: "button", label: "Put the points back", act: clear },
  ],
  init: clear,
  down(s, g) { s.grip = reach(g, s)[0]; s.push[s.grip] += reach(g, s)[1] - s.y[s.grip]; work(s); },
  drag(s, g) { s.push[s.grip] += reach(g, s)[1] - s.y[s.grip]; work(s); },
  draw(g, s) {
    const [f, top] = boxes(g, s), { ctx } = g, P = (v) => v.map((y, i) => [f.X(i), g.clamp(f.Y(y), 6, top - 26)]), curve = (p) => { const o = []; for (let i = 0; i < 10; i++) for (let j = 0; j < 8; j++) { const u = j / 8, a = p[Math.max(0, i - 1)], b = p[i], c = p[i + 1], d = p[Math.min(10, i + 2)], h = (k) => 0.5 * (2 * b[k] + (c[k] - a[k]) * u + (2 * a[k] - 5 * b[k] + 4 * c[k] - d[k]) * u * u + (3 * b[k] - a[k] - 3 * c[k] + d[k]) * u ** 3); o.push([h(0), h(1)]); } o.push(p[10]); return o; };
    const Q = curve(P(s.q)), ride = (g.t * 0.16) % 1;
    for (const k of [1, 2]) { const L = curve(P(s.fit[k])); g.fill([...Q, ...L.slice().reverse()], g.phase(HUE[k], k === 1 ? 0.2 : 0.35)); }
    g.line(Q, "rgba(243,236,223,.9)", 6); g.line(Q, g.ground, 3.5);
    for (const k of [1, 2, 3]) { const L = curve(P(s.fit[k])); ctx.save(); ctx.shadowColor = g.phase(HUE[k]); ctx.shadowBlur = 12; g.line(L, g.phase(HUE[k]), k === 3 ? 3 : 2.2); ctx.restore(); const i = Math.floor(ride * (L.length - 1)); g.glow(...L[i], 22, HUE[k], 1); }
    s.y.forEach((y, i) => { const [x, Y] = P(s.y)[i]; g.ring(x, Y, s.pointer.over && reach(g, s)[0] === i ? 9 : 5.5, g.ground, 5); g.ring(x, Y, s.pointer.over && reach(g, s)[0] === i ? 9 : 5.5, g.ink, 1.8); });
    // What each smoother moved, on a stretched scale so that small and large both show.
    const lane = (g.h - top - 12) / 3, m = f.x, X0 = m + (g.w < 480 ? 104 : 130), sq = (v) => Math.asinh(v * 3) / Math.asinh(3 * 60);
    for (const k of [1, 2, 3]) { const y0 = top + lane * (k - 0.5), W = m + f.w - X0; g.line([[X0, y0], [X0 + W, y0]], g.faint, 1); g.text(NAME[k], m, lane < 36 ? y0 + 5 : y0 - 1, { size: 14, color: g.ink }); if (lane >= 36) g.text(s.err[k] < 1e-9 ? "error 0" : `error ${s.err[k] < 100 ? s.err[k].toPrecision(3) : Math.round(s.err[k]).toLocaleString("en")}`, m, y0 + 15, { size: 13 });
      s.fit[k].forEach((v, i) => { const x = X0 + 8 + ((W - 16) * i) / 10, d = v - s.q[i], H = g.clamp(sq(d), -1, 1) * lane * 0.47; if (Math.abs(d) < 1e-7) g.dot(x, y0, 2.5, g.phase(HUE[k])); else { const t = Math.min(9, W / 22) / 2; g.fill([[x - t, y0], [x + t, y0], [x + t, y0 - H], [x - t, y0 - H]], g.phase(HUE[k])); } }); }
    g.text("What each one bent", X0, top - 4, { size: 13 });
  },
  read: (s) => [["Penalise speed", s.err[1].toFixed(1)], ["Penalise acceleration", s.err[2].toFixed(2)], ["Penalise jerk", s.err[3] < 1e-9 ? "0" : s.err[3].toFixed(3), s.err[3] < 1e-9 ? "still" : ""]],
  say: (s) => { const moved = s.push.some((v) => Math.abs(v) > 1e-9); return moved ? "You broke the arc. Each smoother now has to trade staying near your point against its own idea of smooth." : s.noise ? "With jitter added, each smoother pulls the zigzag in. Charging for speed flattens the arc as well; charging for jerk leaves the arc and cuts the jitter." : Math.abs(s.a) < 0.03 ? "A straight ramp has no acceleration, so two of the three smoothers leave it alone. Only the speed charge drags it flat." : "The data is already a perfect arc. Charging for speed drags it flat, charging for acceleration bends its ends, and charging for jerk changes nothing at all."; },
};
