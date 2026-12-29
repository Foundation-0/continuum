// Building-block curves for one particle in a bowl: plain powers x^i blended into Hermite shapes, each times the same
// bell curve and scaled to size 1. The square shows how alike each pair is. The browser then runs a Cholesky test on it.
import { cholesky, glide, still } from "./_g4.js";
const FULL = 44;
// Row i: the power x^i written in the Hermite shapes, scaled to length 1. All entries are nonnegative.
export const powers = (n = FULL) => { let row = Array(n).fill(0); row[0] = 1; const out = [row]; for (let i = 1; i < n; i++) { const next = Array(n).fill(0); for (let k = 0; k < i; k++) { next[k + 1] += row[k] * Math.sqrt((k + 1) / 2); if (k) next[k - 1] += row[k] * Math.sqrt(k / 2); } const r = Math.hypot(...next); row = next.map((v) => v / r); out.push(row); } return out; };
const C = powers();
export function blend(n, u) { return C.slice(0, n).map((r, i) => { const q = r.slice(0, n).map((v, k) => (1 - u) * v + (k === i ? u : 0)), l = Math.hypot(...q); return q.map((v) => v / l); }); }
export const alike = (R) => R.map((a) => R.map((b) => { let t = 0; for (let k = 0; k < a.length; k++) t += a[k] * b[k]; return t; }));
// The same table, each entry rounded once, straight from the averages (2r−1)!!/2^r, as one would build it from raw powers.
export const rawTest = (n) => { const m = [1]; for (let r = 1, f = 1n; r < n; r++) { f *= BigInt(2 * r - 1); m[r] = Number(f) / 2 ** r; } return cholesky(Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => ((i + j) % 2 ? 0 : m[(i + j) / 2])))); };
const SPAN = 9, PX = 220, SHAPES = Array.from({ length: PX + 1 }, (_, i) => { const x = -SPAN + (2 * SPAN * i) / PX, h = [Math.PI ** -0.25 * Math.exp((-x * x) / 2)]; h[1] = Math.SQRT2 * x * h[0]; for (let k = 2; k < FULL; k++) h[k] = Math.sqrt(2 / k) * x * h[k - 1] - Math.sqrt((k - 1) / k) * h[k - 2]; return h; });
const build = (s) => { const n = s.n, R = blend(n, s.u); s.G = alike(R); s.curves = R.map((r) => SHAPES.map((h) => { let t = 0; for (let k = 0; k < n; k++) t += r[k] * h[k]; return t; })); s.test = s.u === 0 ? rawTest(n) : cholesky(s.G); s.pick = Math.min(s.pick, n - 3); s.key = [n, s.u].join(); s.shot = null; };

export default {
  live: true,
  controls: [
    { type: "button", label: "Plain powers", act: (s) => { s.goal = 0; } }, { type: "button", label: "Better rulers", act: (s) => { s.goal = 1; } },
    { id: "u", label: "Blend from one to the other", min: 0, max: 1, step: 0.01, value: 0, fmt: (v) => `${Math.round(100 * v)}%`, act: (s) => { s.goal = null; } },
    { id: "n", label: "Number of shapes", min: 8, max: FULL, step: 1, value: 40 },
  ],
  init(s) { s.pick = 24; s.goal = null; build(s); },
  down(s, g) { this.drag(s, g); },
  drag(s) { const { x, y } = s.pointer, a = s.area; if (!a) return; if (y < a.y0 || y > a.y1 || x > a.x1) return; s.pick = Math.max(0, Math.min(s.n - 3, Math.round(((a.y1 - y) / (a.y1 - a.y0)) * (s.n - 1)))); },
  draw(g, s) {
    if (s.goal != null) { const d = s.goal - s.u; glide(s, "u", Math.abs(d) < 0.012 || still() ? s.goal : +(s.u + Math.sign(d) * Math.min(Math.abs(d), 0.55 * g.dt)).toFixed(4)); if (s.u === s.goal) s.goal = null; }
    if (s.key !== [s.n, s.u].join()) build(s);
    const { w, h, ctx } = g, side = w > 560, n = s.n, sq = side ? Math.min(w * 0.4, h - 84) : Math.min(w - 60, h * 0.36), W = side ? w - sq - 44 : w - 24, y0 = 72, y1 = side ? h - 30 : h - sq - 56, gapY = (y1 - y0) / (n - 1), amp = Math.max(24, gapY * 5); s.area = { y0, y1, x1: 12 + W };
    const X = (i) => 12 + (W * i) / PX, one = (k, col, wd) => { const b = y1 - k * gapY, pts = s.curves[k].map((v, i) => [X(i), b - v * amp]); if (col) g.line(pts, col, wd); return pts; };
    for (let k = n - 1; k >= 0; k--) { const pts = one(k); g.fill([...pts, [12 + W, y1 - k * gapY + 3], [12, y1 - k * gapY + 3]], "rgba(13,11,21,.62)"); g.line(pts, `rgba(214,204,228,${0.35 + 0.35 * (k / n)})`, 1.1); }
    one(s.pick, g.phase(0), 2.6); one(s.pick + 2, g.phase(0.5), 2.6);
    g.text(s.u < 0.5 ? "Plain powers: 1, x, x\u00b2, x\u00b3 \u2026" : "Hermite shapes", 12, 22, { color: g.ink, size: 15 });
    const sx = side ? w - sq - 14 : (w - sq) / 2, sy = side ? (h - sq) / 2 + 6 : h - sq - 14; if (!s.shot) { const c = (s.shot = document.createElement("canvas")), im = new ImageData(n, n); c.width = c.height = n; for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) { const q = 4 * ((n - 1 - i) * n + j), v = Math.min(1, Math.abs(s.G[i][j])); im.data[q] = 243; im.data[q + 1] = 236; im.data[q + 2] = 223; im.data[q + 3] = 14 + 241 * v ** 2; } c.getContext("2d").putImageData(im, 0, 0); }
    ctx.imageSmoothingEnabled = false; ctx.drawImage(s.shot, sx, sy, sq, sq); const c = sq / n, ring = (i, j) => { ctx.strokeStyle = g.phase(0.25); ctx.lineWidth = 2; ctx.strokeRect(sx + j * c - 1, sy + (n - 1 - i) * c - 1, c + 2, c + 2); }; ring(s.pick + 2, s.pick); ring(s.pick, s.pick + 2);
    g.text("How alike each pair is", sx + sq / 2, sy - 10, { align: "center", color: g.ink });
  },
  read: (s) => [["Likeness of the lit pair", `${(100 * Math.abs(s.G[s.pick][s.pick + 2])).toFixed(1)}%`, Math.abs(s.G[s.pick][s.pick + 2]) > 0.9 ? "wrong" : "still"], ["This browser's test", s.test.ok ? "passes, correct" : "fails, wrong", s.test.ok ? "still" : "wrong"]],
  say: (s) => s.u === 0 ? `Every high power looks like the next one, so a broad band of the square is lit. ${s.test.ok ? "The test still passes. Add shapes." : "This wave is real and must pass the test, yet your browser rejects it: telling these curves apart needs more digits than it has."}` : s.u === 1 ? "Now each shape wiggles in its own way and only the diagonal is lit. The question is the same, but the browser gets it right with room to spare." : s.test.ok ? "Half way: the curves are coming apart, and the test already passes." : "The curves are still too alike for this browser to tell apart.",
};
