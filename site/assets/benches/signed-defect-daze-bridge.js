// Squared length Q(u) = across² + σ·up². For any σ, positive, zero or negative, a parallelogram obeys
// Q(diagonal 1) + Q(diagonal 2) = 2Q(side 1) + 2Q(side 2). Computed in whole tenths, so equality is exact.
export const Q10 = (s10, [a, b]) => 10 * a * a + s10 * b * b;
const sub = (p, q) => [p[0] - q[0], p[1] - q[1]];
export const pieces = (s10, x, y, z) => { const w = [y[0] + z[0] - x[0], y[1] + z[1] - x[1]]; return { w, diag: [Q10(s10, sub(x, w)), Q10(s10, sub(y, z))], side: [Q10(s10, sub(x, y)), Q10(s10, sub(x, z))] }; };
export const defect = (s10, x, y, z) => { const { diag, side } = pieces(s10, x, y, z); return diag[0] + diag[1] - 2 * side[0] - 2 * side[1]; };
export const pell = ([x, y]) => [3 * x + 4 * y, 2 * x + 3 * y];

const LEVELS = [1, 2, 4, 7, 11, 16, 22, 30, 40], num = (v) => `${v < 0 ? "−" : ""}${(Math.abs(v) / 10).toFixed(1)}`;
const plane = (g) => { const wide = g.w > 620, W = wide ? g.w * 0.66 : g.w, H = wide ? g.h : g.h * 0.62, k = Math.min(W / 9.4, H / 7.4); return { W, H, k, X: ([a, b]) => [W / 2 + k * a, H / 2 - k * b], inv: (x, y) => [(x - W / 2) / k, (H / 2 - y) / k] }; };
export default {
  live: true, touch: "none",
  controls: [
    { id: "sig", label: "How the up direction counts", min: -3, max: 3, step: 0.1, value: 1, fmt: (v) => `${v < 0 ? "−" : "+"}${Math.abs(v).toFixed(1)}`, act: (s) => s.set("turn", false) },
    { id: "turn", type: "toggle", label: "Turn the dial for me", value: true, act: (s) => { s.c = Math.acos(Math.max(-1, Math.min(1, (s.sig + 0.5) / 2.2))); } },
    { type: "button", label: "Ordinary paper", act: (s) => { s.set("turn", false); s.set("sig", 1); } }, { type: "button", label: "Spacetime", act: (s) => { s.set("turn", false); s.set("sig", -1); } },
  ],
  init(s) { s.p = [[-2, -1], [1, -2], [0, 2]]; s.c = 1.35; s.sig = 1; },
  down(s, g) { const f = plane(g); let b = 40; s.grip = null; s.p.forEach((p, i) => { const [x, y] = f.X(p), d = Math.hypot(x - s.pointer.x, y - s.pointer.y); if (d < b) { b = d; s.grip = i; } }); },
  drag(s, g) { if (s.grip == null) return; const f = plane(g), q = f.inv(s.pointer.x, s.pointer.y), hx = Math.floor((f.W / 2 - 14) / f.k), hy = Math.floor((f.H / 2 - 14) / f.k), c = [Math.round(g.clamp(q[0], -hx, hx)), Math.round(g.clamp(q[1], -hy, hy))]; if (!s.p.some((p, i) => i !== s.grip && p[0] === c[0] && p[1] === c[1])) s.p[s.grip] = c; },
  draw(g, s) {
    if (s.turn) { s.c += g.dt * 0.35; const v = Math.round((-0.5 + 2.2 * Math.cos(s.c)) * 10) / 10; if (v !== s.sig) queueMicrotask(() => s.turn && s.set("sig", v)); }
    const { ctx } = g, f = plane(g), wide = g.w > 620, sg = Math.round(s.sig * 10), real = s.turn ? -0.5 + 2.2 * Math.cos(s.c) : s.sig, [x, y, z] = s.p, q = (s.q = pieces(sg, x, y, z)), X = f.X;
    ctx.save(); ctx.beginPath(); ctx.rect(0, 0, f.W, f.H); ctx.clip();
    for (let i = -6; i <= 6; i++) for (let j = -5; j <= 5; j++) g.dot(...X([i, j]), 1.2, "rgba(200,190,215,.35)");
    // Every curve: points at the same squared length from corner x. Above zero one colour, below zero the other.
    const trace = (fn, a, b, color, width) => { const pts = []; for (let i = 0; i <= 80; i++) { const [u, v] = fn(a + ((b - a) * i) / 80); pts.push(X([x[0] + u, x[1] + v])); } g.line(pts, color, width); }, mag = Math.sqrt(Math.max(1e-6, Math.abs(real)));
    LEVELS.forEach((L, n) => { const r = Math.sqrt(L), c = (h) => g.phase(h, 0.75 - n * 0.06), wd = n ? 1.3 : 2.4, T = Math.asinh(16 / r), U = Math.asinh((16 * mag) / r);
      if (real > 1e-3) return trace((t) => [r * Math.cos(t), (r / mag) * Math.sin(t)], 0, 2 * Math.PI, c(0.55), wd);
      for (const m of [-1, 1]) if (real > -1e-3) trace((t) => [m * r, t], -16, 16, c(0.55), wd); else { trace((t) => [m * r * Math.cosh(t), (r / mag) * Math.sinh(t)], -Math.max(T, U), Math.max(T, U), c(0.55), wd); trace((t) => [r * Math.sinh(t), (m * r * Math.cosh(t)) / mag], -Math.max(T, U), Math.max(T, U), c(0.02), wd); } });
    if (real <= 0) for (const m of [-1, 1]) { const d = real > -1e-3 ? [0, 1] : [1, m / Math.sqrt(-real)], l = 16 / Math.hypot(...d); g.line([X([x[0] - d[0] * l, x[1] - d[1] * l]), X([x[0] + d[0] * l, x[1] + d[1] * l])], "rgba(243,236,223,.55)", 1.4); }
    const P = [x, y, q.w, z].map(X); g.fill(P, "rgba(10,9,17,.55)"); g.line(P, g.ink, 2.6, true); ctx.setLineDash([7, 6]); g.line([P[0], P[2]], g.ink, 1.8); g.line([P[1], P[3]], g.ink, 1.8); ctx.setLineDash([]);
    const seen = [], tag = (a, b, v, u = 0.5) => { const [tx, ty] = [g.lerp(a[0], b[0], u), g.lerp(a[1], b[1], u)]; if (seen.some((o) => Math.hypot(o[0] - tx, (o[1] - ty) * 1.8) < 40)) return; seen.push([tx, ty]); const t = num(v); ctx.font = '500 13px "JetBrains Mono", monospace'; const w = ctx.measureText(t).width / 2 + 5; ctx.fillStyle = "rgba(10,9,17,.88)"; ctx.fillRect(tx - w, ty - 10, 2 * w, 20); g.text(t, tx, ty + 5, { size: 13, mono: true, align: "center", weight: 500, color: v < 0 ? g.phase(0.02) : v ? g.phase(0.55) : g.ink }); };
    tag(P[0], P[1], q.side[0]); tag(P[0], P[3], q.side[1]); tag(P[0], P[2], q.diag[0], 0.72); tag(P[1], P[3], q.diag[1], 0.28);
    P.forEach((p, i) => { if (i === 2) return g.ring(...p, 5, g.ink, 1.5); g.dot(...p, 12, "rgba(10,9,17,.8)"); g.ring(...p, 11, g.ink, 2); g.dot(...p, 3.5); }); ctx.restore();
    // Two ledgers, both starting at zero: steps up for positive, down for negative. They must end level.
    const A = { x: wide ? f.W + 14 : 20, y: wide ? g.h * 0.16 : f.H + 40, w: wide ? g.w - f.W - 34 : g.w - 40, h: wide ? g.h * 0.72 : g.h - f.H - 56 }, runs = [q.diag, [q.side[0], q.side[0], q.side[1], q.side[1]]].map((l) => { let t = 0; return l.map((v) => [t, (t += v)]); }), all = runs.flat(2), lo = Math.min(0, ...all), hi = Math.max(1, ...all), Y = (v) => A.y + A.h - ((v - lo) / (hi - lo || 1)) * A.h, end = runs[0][1][1];
    g.line([[A.x, Y(0)], [A.x + A.w, Y(0)]], g.faint, 1.2); const half = A.w * 0.4;
    runs.forEach((r, i) => { const x0 = i ? A.x + A.w - half : A.x, bw = half / r.length; r.forEach(([a, b], j) => { const l = x0 + j * bw; g.fill([[l + 2, Y(a)], [l + bw - 2, Y(a)], [l + bw - 2, Y(b)], [l + 2, Y(b)]], g.phase(b < a ? 0.02 : 0.55, 0.75)); g.line([[l + 2, Y(b)], [l + bw + (j < r.length - 1 ? 2 : -2), Y(b)]], g.ink, 1.5); }); g.text(i ? "4 sides" : wide ? "Diagonals" : "2 diagonals", x0 + (i ? half : 0), A.y - 20, { size: 14, color: g.ink, align: i ? "right" : "left" }); });
    g.line([[A.x + half, Y(end)], [A.x + A.w - half, Y(end)]], g.ink, 2.5); g.glow(A.x + A.w / 2, Y(end), 26, end < 0 ? 0.02 : 0.55, 0.9); g.text(num(end), A.x + A.w / 2, Y(end) + (Y(end) < A.y + 24 ? 22 : -12), { size: 14, mono: true, align: "center", color: g.ink });
    s.sums = [runs[0][1][1], runs[1][3][1]];
  },
  read: (s) => [["Diagonals, added up", num(s.sums[0])], ["Four sides, added up", num(s.sums[1])], ["Difference", s.sums[0] === s.sums[1] ? "0" : num(s.sums[0] - s.sums[1]), "still"]],
  say: (s) => { const neg = [...s.q.diag, ...s.q.side].filter((v) => v < 0).length; return s.sig > 0.04 ? "Squared lengths, counted corner to corner. The two diagonals always add up to the four sides. Drag a corner to test it." : s.sig > -0.04 ? "The up direction now counts for nothing. Rings of equal length have opened into straight lines, and the two totals still agree." : neg ? `${["", "One", "Two", "Three", "All four"][neg]}${neg < 4 ? " of the four" : ""} different lengths ${neg === 1 ? "has" : "have"} a negative square now, as can happen in spacetime. The totals still match exactly.` : "Equal lengths now lie on open curves, as in spacetime. The two totals still match exactly."; },
};
