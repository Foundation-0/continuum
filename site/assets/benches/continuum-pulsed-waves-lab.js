// Twin clouds of the same dots get the same moves, one in the order you play, one in the reverse order.
// Stretch: across × 2.4, up ÷ 2.4. Turn: rotate. Whiten: each spread λ along the cloud's own axes becomes λ/(λ + a), a = 0.15.
import { jacobi, still } from "./_g4.js";
const START = [0.3, 10, 0.01].map(Math.sqrt), A = 0.15, COUNT = 1000;
const mul = (P, Q) => P.map((r) => [0, 1, 2].map((j) => r[0] * Q[0][j] + r[1] * Q[1][j] + r[2] * Q[2][j]));
export const whitenPulse = (l, a, u = 1) => l / (u === 1 ? l + a : (l + a) ** u);
export function move(name, M, u = 1, turn = 50) { // apply a fraction u of one move to the cloud's matrix
  if (name === "S") return mul([[2.4 ** u, 0, 0], [0, 1 / 2.4 ** u, 0], [0, 0, 1]], M);
  if (name === "T") { const q = (u * turn * Math.PI) / 180, c = Math.cos(q), s = Math.sin(q); return mul([[c, -s, 0], [s, c, 0], [0, 0, 1]], M); }
  const { values: l, vectors: V } = jacobi(M.map((r) => M.map((q) => r[0] * q[0] + r[1] * q[1] + r[2] * q[2])));
  return mul([0, 1, 2].map((i) => [0, 1, 2].map((j) => l.reduce((t, x, k) => t + V[k][i] * V[k][j] / (Math.max(x, 0) + A) ** (u / 2), 0))), M);
}
export const cloud = () => START.map((x, i) => START.map((_, j) => (i === j ? x : 0)));
export const run = (seq, turn = 50) => [...seq].reduce((M, k) => move(k, M, 1, turn), cloud());
export const gap = (P, Q) => { let d = 0, n = 0; P.forEach((r, i) => r.forEach((x, j) => { d += (x - Q[i][j]) ** 2; n += (x * x + Q[i][j] ** 2) / 2; })); return Math.sqrt(d / n); };
const NAME = { S: "Stretch", T: "Turn", W: "Whiten" }, push = (k) => (s) => { if (s.seq.length >= 6) s.seq = ""; s.seq += k; s.beat = Math.max(0, s.seq.length - (still() ? 0 : 1)); }, back = (q) => [...q].reverse().join("");
const settle = (s) => { s.end = [run(s.seq, s.turn), run(back(s.seq), s.turn)]; s.gap = gap(...s.end); };

export default {
  live: true,
  controls: [
    { type: "button", label: "Stretch", act: push("S") }, { type: "button", label: "Turn", act: push("T") }, { type: "button", label: "Whiten", act: push("W") },
    { type: "button", label: "Mirror the tune", act: (s) => { s.seq = (s.seq.slice(0, 3) + back(s.seq.slice(0, 3)).slice(1)); s.beat = 0; } }, { type: "button", label: "Start over", act: (s) => { s.seq = ""; s.beat = 0; } },
    { id: "turn", label: "Size of each turn", min: 0, max: 180, step: 1, value: 50, fmt: (v) => `${v}\u00b0` },
  ],
  init(s) { const n = () => { let t = -3; for (let i = 0; i < 6; i++) t += Math.random(); return t * 1.41; }; s.pts = Array.from({ length: COUNT }, () => [n(), n(), n()]); s.seq = "ST"; s.beat = 2; s.yaw = 0.25; s.pitch = 0.3; s.cam = 0; },
  drag(s, g, dx, dy) { s.yaw += dx * 0.008; s.pitch = g.clamp(s.pitch + dy * 0.006, -1.4, 1.4); },
  draw(g, s) {
    const { w, h, ctx } = g, L = s.seq.length; settle(s); if (still()) s.beat = L; else s.beat += g.dt * 1.15; if (s.beat > L + 2.6) s.beat = L ? 0 : 0.01;
    const k = Math.min(L, Math.floor(s.beat)), u = k < L ? g.clamp((s.beat - k) * 1.5) : 0, e = u * u * (3 - 2 * u), at = (q) => { let M = run(q.slice(0, k), s.turn); return k < L ? move(q[k], M, e, s.turn) : M; }, twins = [at(s.seq), at(back(s.seq))];
    const reach = (i, j) => Math.max(...twins.map((M) => Math.hypot(...M[i], ...M[j]))), foot = 84, cy = (h - foot) / 2 + 10, goal = Math.min((w * 0.47) / reach(0, 2), ((h - foot) * 0.46) / reach(1, 2)) / 2.5; s.cam = s.cam ? g.lerp(s.cam, goal, Math.min(1, 5 * g.dt)) : goal;
    const P = g.view3(w / 2, cy, s.cam, s.yaw + 0.12 * Math.sin(g.t * 0.4), s.pitch, 40), place = (M, p) => P([M[0][0] * p[0] + M[0][1] * p[1] + M[0][2] * p[2], M[1][0] * p[0] + M[1][1] * p[1] + M[1][2] * p[2], M[2][0] * p[0] + M[2][1] * p[1] + M[2][2] * p[2]]);
    const xy = twins.map((M) => s.pts.map((p) => place(M, p))); ctx.beginPath(); for (let i = 0; i < COUNT; i += 9) { ctx.moveTo(xy[0][i][0], xy[0][i][1]); ctx.lineTo(xy[1][i][0], xy[1][i][1]); } ctx.strokeStyle = "rgba(243,236,223,.13)"; ctx.lineWidth = 1; ctx.stroke();
    for (let part = 0; part < 4; part++) { const c = part % 2, hue = c ? 0.5 : 0, q = xy[c], from = (part >> 1) * (COUNT / 2), to = from + COUNT / 2; ctx.fillStyle = g.phase(hue, 0.13); for (let i = from; i < to; i++) ctx.fillRect(q[i][0] - 3.5, q[i][1] - 3.5, 7, 7); ctx.fillStyle = g.phase(hue, 0.95); for (let i = from; i < to; i++) ctx.fillRect(q[i][0] - 1, q[i][1] - 1, 2, 2); }
    const lane = (q, y, hue, name) => { g.text(name, 12, y + 5, { color: g.phase(hue), size: 14 }); const x0 = w < 420 ? 84 : 130, cw = Math.min(92, (w - x0 - 10) / Math.max(3, L)); [...q].forEach((c, i) => { const on = i === k, done = i < k; ctx.fillStyle = on ? g.phase(hue, 0.95) : g.phase(hue, done ? 0.4 : 0.14); ctx.fillRect(x0 + i * cw, y - 13, cw - 4, 26); g.text(cw > 58 ? NAME[c] : c, x0 + i * cw + (cw - 4) / 2, y + 5, { align: "center", size: 14, color: on ? g.ground : g.ink }); }); if (!L) g.text("press a move", x0, y + 5); };
    g.line([[0, h - foot + 4], [w, h - foot + 4]], g.faint, 1); lane(s.seq, h - 58, 0, w < 420 ? "Forward" : "Your order"); lane(back(s.seq), h - 24, 0.5, w < 420 ? "Reversed" : "Reversed order");
  },
  read: (s) => { const long = (M) => { const v = jacobi(M.map((r) => M.map((q) => r[0] * q[0] + r[1] * q[1] + r[2] * q[2]))).values; return Math.sqrt(Math.max(...v) / Math.min(...v)); }; return [["Twins end apart by", `${(100 * s.gap).toFixed(0)}% of their size`, s.gap < 1e-9 ? "still" : "moves"], ["Longest to shortest, your order", long(s.end[0]).toFixed(1)], ["Reversed", long(s.end[1]).toFixed(1)]]; },
  say: (s) => !s.seq ? "Two copies of one cloud, lying on top of each other. Play some moves." : s.gap < 1e-9 ? s.seq === back(s.seq) ? s.seq.length > 1 ? "This tune reads the same forwards and backwards, so the twins land exactly together again." : "One move alone has no order. Add another." : "These moves do not care about order, so the twins land together." : `The same dots, the same moves, in opposite orders. They part company, ending ${(100 * s.gap).toFixed(0)}% of their size apart. Mirror the tune to bring them back together.`,
};
