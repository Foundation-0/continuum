// Shuffle test on a synthetic ordered table. Score = energy at shifts 1 to 3 over energy at shift 0, computed as in the
// study: standardise, clip at 4, round to quarters, taper by (4 − shift). Colour marks a column's original place.
import { still } from "./_g4.js";
export const N = 90, D = 10;
export const ratio = (c) => (c[1] ** 2 + c[2] ** 2 + c[3] ** 2) / c[0] ** 2;
export function quantise(rows) { const d = rows[0].length, n = rows.length, out = rows.map(() => []); for (let k = 0; k < d; k++) { const m = rows.reduce((t, r) => t + r[k], 0) / n, sd = Math.sqrt(rows.reduce((t, r) => t + (r[k] - m) ** 2, 0) / n) || 1; rows.forEach((r, i) => { out[i][k] = Math.round(4 * Math.min(4, Math.max(-4, (r[k] - m) / sd))); }); } return out; }
export function lags(X, order) { const c = [0, 0, 0, 0], n = order.length; for (let h = 0; h < 4; h++) { let t = 0; for (let i = 0; i + h < n; i++) { const a = X[order[i]], b = X[order[i + h]]; for (let k = 0; k < a.length; k++) t += a[k] * b[k]; } c[h] = (4 - h) * t; } return c; }
export const mix = (n, r = Math.random) => { const o = Array.from({ length: n }, (_, i) => i); for (let i = n - 1; i > 0; i--) { const j = Math.floor(r() * (i + 1)); [o[i], o[j]] = [o[j], o[i]]; } return o; };
const straight = Array.from({ length: N }, (_, i) => i);
// Recorded verdicts: tests down, tables across. w beat the shuffles, . did not.
const TESTS = [["Lopsided spread", "wwwwwwwww"], ["First thirds differ", "wwwwwwwww"], ["Similar neighbours", "wwwwwwwww"], ["First smoother", "wwwwwwwww"], ["Second smoother", "...wwwwww"], ["Second beats first", "........."], ["Wrap-around code", "........w"], ["Special own axes", "........."]];
const TABLES = ["the fly brain map", "the space telescope catalogue", "the old texts", "the first language-model table", "the second language-model table", "the first lattice table", "the second lattice table", "the number triples", "the ancient pitch table"];
function make(s) {
  const seed = s.seed || (s.seed = Array.from({ length: D }, (_, k) => [0.6 + 0.35 * k + 0.3 * Math.random(), 7 * Math.random(), Array.from({ length: N }, () => { let t = -3; for (let i = 0; i < 6; i++) t += Math.random(); return t * 1.41; })]));
  s.X = quantise(straight.map((i) => seed.map(([f, p, e]) => s.order * 1.41 * Math.sin((2 * Math.PI * f * i) / N + p) + (1 - s.order) * e[i]))); s.real = ratio(lags(s.X, straight)); s.scores = []; s.todo = 512; s.place = straight.slice(); s.pos = straight.slice(); s.now = s.real;
}
const once = (s) => { const o = mix(N); s.place = o; s.now = ratio(lags(s.X, o)); s.scores.push(s.now); };

export default {
  live: true,
  controls: [
    { type: "button", label: "Shuffle", act: once }, { type: "button", label: "Put it back in order", act: (s) => { s.place = straight.slice(); s.now = s.real; } },
    { id: "order", label: "Pattern hidden in the made-up table", min: 0, max: 1, step: 0.01, value: 0.85, fmt: (v) => `${Math.round(v * 100)}%`, act: make },
    { type: "choice", id: "view", label: "View", value: "try", options: [["try", "Try it"], ["board", "The study's scoreboard"]] },
  ],
  init(s) { make(s); s.cell = [6, 8]; },
  down(s) { if (s.view === "board" && s.grid) { const { x, y, cw, ch } = s.grid, j = Math.floor((s.pointer.x - x) / cw), i = Math.floor((s.pointer.y - y) / ch); if (i >= 0 && i < 8 && j >= 0 && j < 9) s.cell = [i, j]; } },
  draw(g, s) {
    const { w, h, ctx } = g;
    if (s.view === "board") {
      const left = w < 420 ? 142 : 190, x = left + 8, y = 48, cw = (w - x - 12) / 9, ch = Math.min(52, (h - y - 40) / 8); s.grid = { x, y, cw, ch };
      g.text("Nine tables", x + cw * 4.5, 28, { align: "center", color: g.ink, size: 15 });
      TESTS.forEach(([name, row], i) => { g.text(name, left, y + ch * (i + 0.5) + 5, { align: "right", size: w < 420 ? 13 : 15, color: g.ink }); [...row].forEach((c, j) => { const X = x + j * cw + 2, Y = y + i * ch + 2, W = cw - 4, H = ch - 4; if (c === "w") { ctx.fillStyle = g.phase(0.75, 0.82); ctx.fillRect(X, Y, W, H); } else { ctx.strokeStyle = g.phase(0.25, 0.75); ctx.lineWidth = 1; ctx.strokeRect(X + 0.5, Y + 0.5, W - 1, H - 1); g.line([[X + W * 0.35, Y + H / 2], [X + W * 0.65, Y + H / 2]], g.phase(0.25), 1.5); } }); });
      const [i, j] = s.cell; ctx.strokeStyle = g.ink; ctx.lineWidth = 2; ctx.strokeRect(x + j * cw, y + i * ch, cw, ch); g.text("Filled: beat the shuffles", 12, h - 14, { size: 13, color: g.phase(0.75) }); g.text("Open: did not", w - 12, h - 14, { size: 13, align: "right", color: g.phase(0.25) }); return;
    }
    for (let k = 0; k < (still() ? 512 : 7) && s.todo > 0; k++, s.todo--) s.scores.push(ratio(lags(s.X, mix(N))));
    const top = 34, rh = h * 0.4, cw = (w - 24) / N, ch = rh / D, at = []; s.place.forEach((c, i) => { at[c] = i; });
    for (let c = 0; c < N; c++) { s.pos[c] += (at[c] - s.pos[c]) * Math.min(1, still() ? 1 : 7 * g.dt); const x = 12 + s.pos[c] * cw, lift = Math.sin(Math.min(Math.PI, Math.abs(at[c] - s.pos[c]) * 0.12)) * -14; for (let k = 0; k < D; k++) { const v = g.clamp((s.X[c][k] + 8) / 16); ctx.fillStyle = g.phase(c / N, 0.06 + 0.94 * v * v); ctx.fillRect(x, top + lift + k * ch, cw * 0.86, ch * 0.88); } }
    g.text(w < 480 ? "Colour: each column's first place" : "A made-up table. Each column keeps the colour of its first place.", 12, 22, { color: g.ink });
    const hi = Math.max(0.06, s.real * 1.12, ...s.scores), f = g.frame(12, top + rh + 34, w - 24, h - top - rh - 34 - 34, [0, Math.sqrt(hi)], [0, 1]), B = Math.max(24, Math.round(w / 9)), bins = Array(B).fill(0); for (const v of s.scores) bins[Math.min(B - 1, Math.floor(Math.sqrt(v / hi) * B))]++;
    const most = Math.max(20, ...bins); bins.forEach((n, i) => { if (n) { ctx.fillStyle = "rgba(200,190,220,.62)"; const H = (f.h * 0.9 * Math.sqrt(n / most)); ctx.fillRect(f.x + (i * f.w) / B, f.y + f.h - H, f.w / B - 1.5, H); } });
    g.line([[f.x, f.y + f.h], [f.x + f.w, f.y + f.h]], g.dim, 1); const x = f.X(Math.sqrt(s.real)); g.line([[x, f.y], [x, f.y + f.h]], g.phase(0), 2.5);
    g.glow(f.X(Math.sqrt(s.now)), f.y + f.h, 40, 0, 0.7); const flip = x > w * 0.55; g.text("the original order", x + (flip ? -10 : 10), f.y + 14, { align: flip ? "right" : "left", color: g.phase(0), size: 15 }); g.dot(f.X(Math.sqrt(s.now)), f.y + f.h, 5, g.ink);
    g.text("Score: how alike neighbours are \u2192", w - 12, h - 10, { align: "right", size: 13 }); if (w > 480) g.text(`${s.scores.length} shuffles`, 12, h - 10, { size: 13 });
  },
  read: (s) => { if (s.view === "board") return [["Tests that won on all nine", "4 of 8", "still"], ["Tests that won on none", "2 of 8", "wrong"]]; const beat = s.scores.filter((v) => v >= s.real).length; s.beat = beat; return [["Real order scores", s.real.toFixed(4), "moves"], ["Order on show scores", s.now.toFixed(4)], ["Shuffles that did as well", `${beat} of ${s.scores.length}`, beat / s.scores.length > 0.05 ? "wrong" : "still"]]; },
  say: (s) => { if (s.view === "board") { const [i, j] = s.cell, won = TESTS[i][1][j] === "w"; return `${TESTS[i][0]}, on ${TABLES[j]}: the real result ${won ? "beat" : "did not beat"} the comparison. Tap any tile. The misses are part of the finding.`; }
    const beat = s.beat || 0; return beat > s.scores.length * 0.05 ? "Plenty of shuffles score as well as the real order. Here the order carries no message this test can hear." : beat ? "The real order beats nearly every shuffle, so its order probably carries something." : `Same columns, new order: the likeness between neighbours collapses. None of ${s.scores.length} shuffles comes near the real order.`; },
};
