// The audited claim: forcing a fit to silence one awkward reading raises its total error by e²/|p|². The published route uses that
// formula. The fresh route never sees it: it solves the constrained fit from scratch (3 × 3 linear equations) and adds up the error.
import { rng, wrap } from "./_g6.js";
const dot = (a, b) => a.reduce((s, v, i) => s + v * b[i], 0);
function solve(M, v) { const n = v.length, A = M.map((r, i) => [...r, v[i]]); for (let c = 0; c < n; c++) { let p = c; for (let r = c; r < n; r++) if (Math.abs(A[r][c]) > Math.abs(A[p][c])) p = r; if (Math.abs(A[p][c]) < 1e-9) return null; [A[c], A[p]] = [A[p], A[c]]; for (let r = 0; r < n; r++) if (r !== c) { const f = A[r][c] / A[c][c]; for (let k = c; k <= n; k++) A[r][k] -= f * A[c][k]; } } return A.map((r, i) => r[n] / r[i]); }
export function draw(r) { const int = (k) => Math.floor(r() * (2 * k + 1)) - k, vec = (k) => Array.from({ length: 5 }, () => int(k)); return { phi: [vec(4), vec(4)], y: vec(5), a: vec(4) }; }
export function published({ phi: [f, h], y, a }, mistake = false) { // best fit, then the short formula
  const G = [[dot(f, f), dot(f, h)], [dot(f, h), dot(h, h)]], t = solve(G, [dot(f, y), dot(h, y)]), q = solve(G, [dot(f, a), dot(h, a)]); if (!t || !q) return null;
  const res = y.map((v, i) => v - t[0] * f[i] - t[1] * h[i]), p = f.map((v, i) => q[0] * v + q[1] * h[i]), e = dot(a, res), below = mistake ? dot(a, a) : dot(p, p); return dot(p, p) < 1e-9 || Math.abs(e) < 1e-9 ? null : dot(res, res) + (e * e) / below; }
export function fresh({ phi: [f, h], y, a }) { // minimise |y - fθ₁ - hθ₂|² subject to a · (y - fθ₁ - hθ₂) = 0
  const t = solve([[dot(f, f), dot(f, h), dot(a, f)], [dot(f, h), dot(h, h), dot(a, h)], [dot(a, f), dot(a, h), 0]], [dot(f, y), dot(h, y), dot(a, y)]); return t && dot(...[0, 0].map(() => y.map((v, i) => v - t[0] * f[i] - t[1] * h[i]))); }
export function cases(n = 400, seed = 20261122) { const r = rng(seed), out = []; while (out.length < n) { const c = draw(r), good = published(c); if (good !== null) out.push({ good, bad: published(c, true), fresh: fresh(c) }); } return out; }
const TEN = ["1", "10", "100", "1,000", "10,000"];
export const agree = (a, b) => Math.abs(a - b) <= 1e-7 * (1 + Math.abs(a));
const tally = (s) => { s.pairs = s.cases.map((c) => { const x = s.slip ? c.bad : c.good, y = s.by === "same" ? x : c.fresh; return [x, y, agree(x, y)]; }); };
export default {
  live: true,
  controls: [
    { id: "by", type: "choice", label: "Who checks", value: "fresh", options: [["same", "Rerun the same program"], ["fresh", "Write a fresh one"]], act: tally },
    { id: "slip", type: "toggle", label: "Hide a mistake in the original", value: false, act: tally },
    { type: "button", label: "400 new cases", act: (s) => { s.cases = cases(400, ++s.seed); tally(s); s.n = 0; } },
  ],
  init(s) { s.seed = 20261122; s.cases = cases(); s.n = 150; tally(s); s.at = s.pairs.map((p) => [p[0], p[1]]); },
  draw(g, s) {
    const { w, h } = g, wide = w > 560, S = wide ? w * 0.62 : w - 66, x0 = wide ? 56 : 50, f = g.frame(x0, 36, S, h - 90, [0, 4], [0, 4]), L = (v) => g.clamp(Math.log10(Math.max(1, v)), 0, 4), k = Math.min(1, g.dt * 6);
    s.n = Math.min(400, s.n + g.dt * 95); s.ok = 0;
    for (let e = 0; e <= 4; e++) { g.line([[f.X(e), f.y], [f.X(e), f.y + f.h]], g.faint, 0.6); g.line([[f.x, f.Y(e)], [f.x + f.w, f.Y(e)]], g.faint, 0.6); g.text(TEN[e], f.X(e) + (e === 4 && !wide ? 16 : 0), f.y + f.h + 18, { size: 13, align: e === 4 && !wide ? "right" : "center" }); if (e) g.text(TEN[e], f.x - 7, f.Y(e) + 4, { size: 13, align: "right" }); }
    g.line([[f.X(0), f.Y(0)], [f.X(4), f.Y(4)]], g.dim, 1.2); g.text("What the original program says", f.x + f.w / 2, f.y + f.h + 38, { size: 14, align: "center" });
    g.text(s.by === "same" ? "What the same program says again" : "What the fresh program says", f.x, 20, { size: 14 });
    for (let i = 0; i < Math.floor(s.n); i++) { const [x, y, ok] = s.pairs[i], a = s.at[i], age = g.clamp((s.n - i) / 22); a[0] += (L(x) - a[0]) * k; a[1] += (L(y) - a[1]) * k; s.ok += ok; const X = f.X(a[0]), Y = g.lerp(f.y - 20, f.Y(a[1]), 1 - (1 - age) ** 3); if (!ok) g.line([[X, Y], [X, f.Y(a[0])]], g.phase(0.25, 0.28), 1); g.glow(X, Y, 9 + 12 * (1 - age), ok ? 0.75 : 0.25, 0.85); g.dot(X, Y, 1.7); }
    const shown = Math.floor(s.n), all = s.ok === shown; s.shown = shown; if (wide) { const x = f.x + f.w + 34, W = w - x - 18; g.text(`${s.ok}`, x, h * 0.36, { size: 58, color: g.ink, weight: 500 }); g.text(`of ${shown} agree`, x, h * 0.36 + 28, { size: 16 }); wrap(g, s.slip ? (s.by === "same" ? "The mistake is there. This check cannot see it." : "Every light off the line is a case the mistake got wrong.") : "Lights on the line: both programs give the same number.", x, h * 0.36 + 66, W, { size: 15, color: s.slip ? g.ink : g.dim }); }
    else g.text(`${s.ok} of ${shown} agree`, f.x + f.w - 8, f.y + f.h - 14, { size: 18, color: g.ink, align: "right" }); s.all = all;
  },
  read: (s) => [["Cases that agree", `${s.ok} of ${s.shown}`, s.all ? "still" : "moves"], ["Is the original right?", s.slip ? "no" : "yes", s.slip ? "moves" : "still"]],
  say: (s) => s.slip ? (s.by === "same" ? "A perfect line, and every number on it is suspect. Running the same broken calculator twice only proves it breaks the same way." : "The fresh program shares no code with the original, so the hidden mistake shows at once. Now rerun the same program and watch the alarm vanish.") : s.by === "same" ? "Everything agrees, as it must: this is one program compared with itself. It tells you very little." : "Each light is one random problem solved by two unrelated programs. They land on the line together. Now hide a mistake.",
};
