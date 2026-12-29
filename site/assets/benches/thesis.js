// Two routes. π = block averages, T = the fine rule, T′ = the same rule on averages. The mismatch is max |π(Tx) - T′(πx)|.
// Diffusion: x ← x + k(left - 2x + right), k = 1/4 (k/b² on blocks). Chaos: x ← 4x(1 - x), where the gap is 4 × variance.
import { raster, rng } from "./_g6.js";
export const N = 240, K = 0.25;
export const smooth = (x, k = K) => x.map((v, i) => v + k * (x[(i + x.length - 1) % x.length] - 2 * v + x[(i + 1) % x.length]));
export const chaos = (x) => x.map((v) => 4 * v * (1 - v));
export const zoom = (x, b) => Float64Array.from({ length: x.length / b }, (_, j) => { let t = 0; for (let i = 0; i < b; i++) t += x[j * b + i]; return t / b; });
export const variance = (x, b) => { const m = zoom(x, b); return m.map((v, j) => { let t = 0; for (let i = 0; i < b; i++) t += (x[j * b + i] - v) ** 2; return t / b; }); };
const fine = { mix: (x) => smooth(x), wild: chaos }, coarse = { mix: (m, b) => smooth(m, K / (b * b)), wild: chaos };
export const defect = (x, b, rule) => { const a = zoom(fine[rule](x), b), c = coarse[rule](zoom(x, b), b); return Math.max(...a.map((v, i) => Math.abs(v - c[i]))); };
const ROWS = 60, PER = { mix: 16, wild: 1 };
export function seedField() { const r = rng(11), h = [0, 1, 2, 3, 4].map(() => [r(), 0.05 + 0.07 * r(), 0.22 + 0.3 * r()]); const f = Float64Array.from({ length: N }, (_, i) => { let v = 0; for (const [c, s, a] of h) { const d = Math.min(Math.abs(i / N - c), 1 - Math.abs(i / N - c)); v += a * Math.exp(-((d / s) ** 2)); } return v; }), hi = Math.max(...f), lo = Math.min(...f); return f.map((v, i) => 0.05 + 0.83 * (v - lo) / (hi - lo) + 0.002 * Math.sin(i * 1.3)); }
const begin = (s) => { s.x = seedField(); s.m = zoom(s.x, s.b); s.row = 0; s.wait = 0; s.hist = [new Float32Array(N * ROWS), new Float32Array(N * ROWS), new Float32Array(N * ROWS)]; s.fresh = true; for (let i = 0; i < 12; i++) tick(s); };
function tick(s) { const a = zoom(s.x, s.b), k = s.row * N; for (let i = 0; i < N; i++) { const j = Math.floor(i / s.b); s.hist[0][k + i] = s.x[i]; s.hist[1][k + i] = a[j]; s.hist[2][k + i] = s.m[j]; } s.delta = defect(s.x, s.b, s.rule); s.apart = Math.max(...a.map((v, i) => Math.abs(v - s.m[i]))); s.gap = Math.max(...variance(s.x, s.b)) * 4; for (let n = 0; n < PER[s.rule]; n++) { s.x = fine[s.rule](s.x); s.m = coarse[s.rule](s.m, s.b); } s.row++; s.fresh = true; }
export default {
  live: true,
  controls: [
    { id: "rule", type: "choice", label: "How the small parts move", value: "wild", options: [["mix", "They blend, like dye"], ["wild", "They jump, chaotically"]], act: begin },
    { id: "b", label: "Cells averaged into one", min: 0, max: 7, step: 1, value: 4, fmt: (v) => String([1, 2, 4, 6, 8, 12, 20, 40][v] ?? v), act: (s) => { s.pick = s.b; s.b = [1, 2, 4, 6, 8, 12, 20, 40][s.b]; begin(s); } },
    { type: "button", label: "Run again", act: begin },
  ],
  init(s) { s.b = 8; begin(s); },
  drag(s, g) { const p = s.panes?.find((q) => s.pointer.x > q.x && s.pointer.x < q.x + q.w); if (!p || s.row >= ROWS) return; const c = ((s.pointer.x - p.x) / p.w) * N, old = zoom(s.x, s.b); s.x = s.x.map((v, i) => { const d = Math.abs(i - c); return Math.min(0.99, v + 0.5 * Math.exp(-((Math.min(d, N - d) / 7) ** 2))); }); const now = zoom(s.x, s.b); s.m = s.m.map((v, i) => Math.min(1, v + now[i] - old[i])); }, down(s, g) { this.drag(s, g); },
  draw(g, s) {
    s.clock = (s.clock || 0) + g.dt; while (s.clock > 0.13) { s.clock -= 0.13; if (s.row < ROWS) tick(s); else if ((s.wait += 0.13) > 5) begin(s); }
    const { w, h } = g, gap = w < 500 ? 9 : 18, pw = (w - gap * 4) / 3, y = w < 500 ? 62 : 52, H = h - y - (w < 500 ? 74 : 78), hue = [null, 0.02, 0.62]; s.panes = [0, 1, 2].map((i) => ({ x: gap + i * (pw + gap), w: pw }));
    const name = w < 500 ? [["The fine", "world"], ["Move, then", "zoom out"], ["Zoom out,", "then move"]] : [["The fine world"], ["Move, then zoom out"], ["Zoom out, then move"]];
    s.panes.forEach((p, i) => { const rgb = i ? g.phaseRGB(hue[i]) : [243, 236, 223], H0 = s.hist[i];
      raster(g, s, `im${i}`, p.x, y, pw, H, N, ROWS, s.fresh ? (a, b, o) => { const v = H0[b * N + a], hot = Math.max(0, v - 0.6) * 160; o[0] = Math.min(255, rgb[0] + hot); o[1] = Math.min(255, rgb[1] + hot); o[2] = Math.min(255, rgb[2] + hot); o[3] = b < s.row ? 0.03 + 0.95 * v ** 1.3 : 0; } : null, false);
      name[i].forEach((t, j) => g.text(t, p.x + pw / 2, 24 + j * 17 + (w < 500 ? 0 : 8), { size: 14, color: g.ink, align: "center" })); g.line([[p.x, y], [p.x + pw, y], [p.x + pw, y + H], [p.x, y + H]], g.faint, 1, true);
      const Y = y + (s.row / ROWS) * H; if (s.row < ROWS) { g.line([[p.x, Y], [p.x + pw, Y]], g.ink, 1.4); } }); s.fresh = false;
    // How far apart the two coarse pictures are now, block by block.
    const [, A, B] = s.panes, x0 = A.x, W = B.x + pw - A.x, y1 = h - 22, k = Math.max(0, s.row - 1) * N, nb = N / s.b; g.text(w < 500 ? "Gap between" : "Gap between the two", gap, y1 - 18, { size: 13 }); g.text(w < 500 ? "the two" : "zoomed-out pictures", gap, y1 - 1, { size: 13 }); g.line([[x0, y1], [x0 + W, y1]], g.faint, 1);
    for (let j = 0; j < nb; j++) { const d = Math.abs(s.hist[1][k + j * s.b] - s.hist[2][k + j * s.b]); if (d > 0.004) { g.ctx.fillStyle = g.phase(0.25, 0.9); g.ctx.fillRect(x0 + (j / nb) * W + 0.5, y1 - 40 * d - 1, Math.max(1, W / nb - 1), 40 * d + 1); } }
  },
  read: (s) => [["Mismatch after one step", s.delta.toFixed(4), s.delta > 0.02 ? "moves" : "still"], ["Gap now", s.apart.toFixed(3), s.apart > 0.05 ? "moves" : "still"], ...(s.rule === "wild" ? [["Biggest spread inside a block, times 4", s.gap.toFixed(4)]] : [])],
  say: (s) => s.b === 1 ? "Nothing is averaged, so the two routes are the same route. Now zoom out." : s.rule === "mix" ? "Both routes paint almost the same picture. Here the zoomed-out view stands on its own: you may forget the small parts. (Checked for this pattern only. Drag to add dye.)" : "The two routes start alike and soon disagree completely. The average of a square is not the square of the average, so this zoomed-out view cannot run on its own.",
};
