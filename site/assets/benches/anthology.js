// Eight synthetic signals and one honest count: r = exp(-Σ p ln p) with p the shares of the covariance eigenvalues,
// from 8 (all independent) to 1. A sine shared with free timings fills two patterns, so sharing leads to 2.
import { rng, normal } from "./_g6.js";
export const C = 8, WIN = 260;
export function eigen(M) { // Jacobi rotations for a small symmetric matrix; returns eigenvalues
  const n = M.length, a = M.map((r) => [...r]); for (let sweep = 0; sweep < 12; sweep++) for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) { if (Math.abs(a[p][q]) < 1e-14) continue;
    const t0 = (a[q][q] - a[p][p]) / (2 * a[p][q]), t = Math.sign(t0 || 1) / (Math.abs(t0) + Math.hypot(t0, 1)), c = 1 / Math.hypot(t, 1), s = t * c;
    for (let k = 0; k < n; k++) { const x = a[k][p], y = a[k][q]; a[k][p] = c * x - s * y; a[k][q] = s * x + c * y; } for (let k = 0; k < n; k++) { const x = a[p][k], y = a[q][k]; a[p][k] = c * x - s * y; a[q][k] = s * x + c * y; } } return a.map((r, i) => Math.max(0, r[i])).sort((x, y) => y - x); }
export function rank(X) { const n = X[0].length, z = X.map((x) => { const m = x.reduce((a, b) => a + b) / n; return x.map((v) => v - m); }), M = z.map((x) => z.map((y) => { let t = 0; for (let i = 0; i < n; i++) t += x[i] * y[i]; return t / n; })), l = eigen(M), S = l.reduce((a, b) => a + b); const p = l.map((v) => v / S); return { p, r: Math.exp(-p.reduce((a, v) => a + (v > 1e-15 ? v * Math.log(v) : 0), 0)) }; }
const LEN = 4096, SMOOTH = 7, FREQ = 0.0245;
export function noise(seed) { const r = rng(seed), raw = Array.from({ length: LEN }, () => normal(r)); return Float64Array.from(raw, (_, i) => { let t = 0; for (let k = -SMOOTH * 2; k <= SMOOTH * 2; k++) t += raw[(i + k + LEN) % LEN] * Math.exp(-((k / SMOOTH) ** 2)); return t / Math.sqrt(SMOOTH * 1.2533) * 0.72; }); }
export const signal = (noises, c, i, s, drift) => (1 - s) * noises[c][((i % LEN) + LEN) % LEN] + s * Math.sin(2 * Math.PI * (FREQ * i + c / C));
const SLOPE = [1, -0.8, 1.3, -1.1, 0.7, -1.4, 0.9, -0.6];
export default {
  live: true,
  controls: [
    { id: "s", label: "How much the signals share one rhythm", min: 0, max: 1, step: 0.01, value: 0, fmt: (v) => `${Math.round(100 * v)}%`, act: (s) => { s.auto = false; } },
    { type: "button", label: "Fall into step", act: (s) => { s.set("drift", false); s.auto = 1; } }, { type: "button", label: "Drift apart", act: (s) => { s.auto = -1; } },
    { id: "drift", type: "toggle", label: "Trick: unrelated slow drifts", value: false, act: (s) => { if (s.drift) { s.set("s", 0); s.auto = false; } } },
  ],
  init(s) { s.n = Array.from({ length: C }, (_, c) => noise(40 + c)); s.auto = 1; s.set("s", 0.35); s.pull = 0; },
  draw(g, s) {
    const { w, h } = g; if (s.auto) { const v = g.clamp(s.s + s.auto * g.dt * 0.13); s.set("s", v); if (v === 0 || v === 1) s.auto = 0; } s.pull += ((s.drift ? 1 : 0) - s.pull) * Math.min(1, g.dt * 4);
    const from = Math.floor(g.t * 42), sub = (g.t * 42) % 1, X = Array.from({ length: C }, (_, c) => Array.from({ length: WIN + 1 }, (_, i) => signal(s.n, c, from + i, s.s) + s.pull * SLOPE[c] * 5 * (i / WIN - 0.5))); s.q = rank(X);
    const bar = w < 500 ? 54 : 96, x0 = 14, W = w - bar - 40, top = 44, gap = (h - top - 46) / C, amp = gap * 0.36;
    for (let c = 0; c < C; c++) { const y = top + gap * (c + 0.5), k = 1 / (1 + 1.6 * s.pull), pts = X[c].map((v, i) => [x0 + ((i - sub) / WIN) * W, y - amp * v * k]).slice(1);
      g.ctx.save(); g.ctx.globalCompositeOperation = "lighter"; g.line(pts, g.phase(c / C, 0.16), 9); g.line(pts, g.phase(c / C, 0.32), 4); g.ctx.restore(); g.line(pts, g.ink, 1.3); const e = pts[pts.length - 1]; g.glow(...e, 15, c / C, 0.95); g.dot(...e, 2.4); }
    if (s.s > 0.5 && !s.drift) { const crest = []; for (let c = 0; c < C; c++) for (let n = 0; n < 9; n++) { const i = ((0.25 - c / C + n + Math.floor(FREQ * from)) / FREQ) - from; if (i > 2 && i < WIN) (crest[n] ||= []).push([x0 + ((i - sub) / WIN) * W, top + gap * (c + 0.5) - amp]); } for (const q of crest) if (q?.length > 1) g.line(q, `rgba(243,236,223,${0.5 * (s.s - 0.5)})`, 1); }
    const bx = w - bar - 8, H = h - top - 46; g.text(w < 500 ? "Patterns" : "Patterns found", w - 12, 24, { size: 13, align: "right" }); g.text(w < 500 ? "Synthetic signals" : "Synthetic signals, made in your browser", x0, 24, { size: 13 });
    let y = top + H; s.q.p.forEach((p, i) => { const t = p * H; y -= t; if (t > 1) { g.ctx.fillStyle = `rgba(243,236,223,${0.85 - 0.09 * i})`; g.ctx.fillRect(bx, y, bar, Math.max(1, t - 2)); } });
    g.text(s.q.r.toFixed(1), bx + bar / 2, h - 16, { size: 22, color: g.ink, align: "center" });
  },
  read: (s) => [["Independent patterns", `${s.q.r.toFixed(2)} of 8`], ["Share of the biggest one", `${(100 * s.q.p[0]).toFixed(0)}%`, s.q.p[0] > 0.45 ? "moves" : "still"]],
  say: (s) => s.drift ? "Careful. Nothing links these eight, each just drifts its own way. Yet the count collapses as if they were one. A low number is a question, never an answer." : s.s < 0.25 ? "Eight signals, each going its own way. Name nothing, just count: about as many patterns as signals." : s.s < 0.75 ? "One rhythm is creeping into all of them. The count of separate patterns falls, though each line still looks messy." : "All eight carry the same rhythm at different moments. The count settles near two: one rhythm and its timing, whatever you choose to call it.",
};
