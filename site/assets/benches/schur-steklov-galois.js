// N = 2M points on a circle, linked at odd steps d with strength 1/(M sin²(πd/N)). Hiding every second point leaves
// links 2/((M+1) sin²(πk/M)). A strength is a fraction exactly when 2d/N (or 2k/M) in lowest terms has denominator 1, 2 or 3.
import { glide } from "./_g2.js";
const gcd = (a, b) => (b ? gcd(b, a % b) : a), clean = (n, d) => d / gcd(n, d) <= 3;
export const link = (M, d) => 1 / (M * Math.sin((Math.PI * d) / (2 * M)) ** 2), reduced = (M, k) => (k ? 2 / ((M + 1) * Math.sin((Math.PI * k) / M) ** 2) : (2 * M * M + 6 * M + 1) / (3 * (M + 1)));
export const linkClean = (M, d) => clean(2 * d, 2 * M), reducedClean = (M, k) => clean(2 * k, M);
export const allBefore = (M) => Array.from({ length: M }, (_, i) => 2 * i + 1).every((d) => linkClean(M, d)), allAfter = (M) => Array.from({ length: M - 1 }, (_, i) => i + 1).every((k) => reducedClean(M, k));
export const fraction = (x) => { for (let q = 1; q < 200; q++) { const p = Math.round(x * q); if (Math.abs(p / q - x) < 1e-10) return q > 1 ? `${p}/${q}` : `${p}`; } return `${x.toFixed(3)}…`; };
const size = (N) => (s) => s.set("N", N);

export default {
  live: true,
  controls: [{ id: "hide", type: "toggle", label: "Hide every second point", value: false }, { id: "N", label: "Points on the ring", min: 2, max: 24, step: 2, value: 12 }, { type: "button", label: "8", act: size(8) }, { type: "button", label: "10", act: size(10) }, { type: "button", label: "12", act: size(12) }],
  init(s) { s.f = 0; s.flash = 0; s.turn = 0; }, down(s) { s.set("hide", !s.hide); },
  draw(g, s) {
    const { w, h, ctx } = g, N = s.N, M = N / 2, was = s.f; s.f = glide(s.f, +s.hide, g.dt, 3.2); if (was < 0.6 && s.f >= 0.6) s.flash = 1; s.flash *= Math.exp(-g.dt * 1.6); const label = N <= 14, cx = w / 2, cy = h / 2 + 4, R = Math.min(w / 2 - (label ? 52 : 18), h / 2 - (label ? 40 : 18)), at = (i, r = R) => { const a = -Math.PI / 2 + (2 * Math.PI * i) / N; return [cx + r * Math.cos(a), cy + r * Math.sin(a)]; };
    g.ring(cx, cy, R, g.faint, 1); ctx.save(); ctx.globalCompositeOperation = "lighter";
    const chord = (i, j, v, top, ok, k) => { if (k < 0.01) return; const e = Math.sqrt(v / top), hue = ok ? 0.02 : 0.5, A = at(i), B = at(j), own = i === 0 || j === 0 ? 1.5 : 1; g.line([A, B], g.phase(hue, 0.13 * k * e * own * (1 + 2 * s.flash)), 11 * e + 3); g.line([A, B], g.phase(hue, Math.min(1, (0.3 + 0.55 * e) * k * own)), 0.9 + 1.7 * e); };
    for (let i = 0; i < N; i++) for (let j = i + 1; j < N; j += 2) chord(i, j, link(M, j - i), link(M, 1), linkClean(M, j - i), 1 - s.f);
    for (let i = 0; i < M; i++) for (let j = i + 1; j < M; j++) chord(2 * i, 2 * j, reduced(M, j - i), M > 1 ? reduced(M, 1) : 1, reducedClean(M, j - i), Math.max(0, s.f * 1.6 - 0.6)); ctx.restore();
    for (let i = 0; i < N; i++) { const odd = i % 2, k = odd ? 1 - s.f : 1, [x, y] = at(i, R * (odd ? 1 + 0.12 * s.f : 1)); g.glow(x, y, 20 * k, i ? 0.02 : 0.75, k * 0.6); g.dot(x, y, (i ? 4.5 : 6.5) * k, `rgba(243,236,223,${k})`); }
    if (label) for (let i = 1; i < N; i++) { const odd = i % 2, k = odd ? Math.max(0, 1 - 2 * s.f) : Math.max(0, 2 * s.f - 1); if (k < 0.02) continue; const v = odd ? link(M, i) : reduced(M, i / 2), ok = odd ? linkClean(M, i) : reducedClean(M, i / 2), [x, y] = at(i, R + 16), c = Math.cos(-Math.PI / 2 + (2 * Math.PI * i) / N); ctx.globalAlpha = k; g.text(fraction(v), x, y, { size: ok ? 16 : 13, base: "middle", align: Math.abs(c) < 0.15 ? "center" : c > 0 ? "left" : "right", color: ok ? g.phase(0.02) : "#a8a0ff" }); ctx.globalAlpha = 1; }
    if (label && N > 2) g.text("links to this point", at(0)[0], at(0)[1] - 16, { size: 13, align: "center" }); if (h > w + 60 || w > 640) { g.dot(18, h - 40, 5, g.phase(0.02)); g.text("a fraction", 30, h - 35); g.dot(18, h - 18, 5, g.phase(0.5)); g.text("irrational", 30, h - 13); }
  },
  read: (s) => { const M = s.N / 2; return [["Before hiding", allBefore(M) ? "all fractions" : "some irrational", allBefore(M) ? "still" : "moves"], ["After hiding", allAfter(M) ? "all fractions" : "some irrational", allAfter(M) ? "still" : "moves"], ["Links per point", s.hide ? M - 1 : M]]; },
  say: (s) => { const M = s.N / 2, a = allBefore(M), b = allAfter(M); return a ? "This small ring is tidy before and after. Every link is already a plain fraction." : !s.hide ? `Violet links have irrational strengths. ${b ? "Hide every second point and see what happens to them." : "Hide every second point and see whether they clear up."}` : b ? `Half the points are hidden, their links were folded into the rest, and every irrational number cancelled. Among even rings like this, only 8 and 12 do that.` : "The irrational numbers are still there after hiding. Try a ring of 8 or 12."; },
};
