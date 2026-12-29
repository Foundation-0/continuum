// N arrows, and the squared volume of the slanted box spanned by every triple of them.
// Brute force visits triangles one by one; the shortcut adds up S = Σ w u uᵀ (w = 1/N) and reads
// Σ over ordered triples of w³ det G = t₁³ − 3t₁t₂ + 2t₃ with tₖ = tr Sᵏ, which is 6·det S in 3D.
import { again, arrow3, dot, rng, box, TAU } from "./_g1.js";
export function table(U, w = 1 / U.length) { const S = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]; for (const u of U) for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) S[i][j] += w * u[i] * u[j]; return S; }
const mul = (A, B) => A.map((r) => B[0].map((_, j) => r.reduce((t, x, k) => t + x * B[k][j], 0))), tr = (A) => A[0][0] + A[1][1] + A[2][2];
export function total(S) { const S2 = mul(S, S), a = tr(S), b = tr(S2), c = tr(mul(S2, S)); return a ** 3 - 3 * a * b + 2 * c; }
export const gram3 = (u, v, w) => { const a = dot(u, u), b = dot(v, v), c = dot(w, w), x = dot(u, v), y = dot(v, w), z = dot(w, u); return a * b * c + 2 * x * y * z - a * y * y - b * z * z - c * x * x; };
// One arrow's share of every triple it belongs to: uᵀ(2B₂)u.
export function share(S, u) { const t = tr(S), S2 = mul(S, S), e2 = (t * t - tr(S2)) / 2; let q = 0; for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) q += u[i] * u[j] * ((i === j ? e2 : 0) - t * S[i][j] + S2[i][j]); return 2 * q; }
export const triangles = (n) => (n * (n - 1) * (n - 2)) / 6;
const gcd = (a, b) => (b ? gcd(b, a % b) : a), c2 = (n) => (n * (n - 1)) / 2;
// The r-th triangle i < j < k; stepping r by a hop coprime to the total visits each one exactly once.
export function nth(r) { let k = Math.floor(Math.cbrt(6 * r)) + 2; while (triangles(k) > r) k--; r -= triangles(k); let j = Math.floor(Math.sqrt(2 * r)) + 1; while (c2(j) > r) j--; return [r - c2(j), j, k]; }
const PACE = 20000, count = (v) => Math.round(2 ** v), big = (n) => Math.round(n).toLocaleString("en-US");
const ago = (t) => (t < 90 ? `${Math.max(1, Math.round(t))} seconds` : t < 5400 ? `${Math.round(t / 60)} minutes` : `${Math.round(t / 3600)} hours`);
function build(s) {
  const r = rng(7), N = count(s.size), f = 1 - s.flat; s.U = Array.from({ length: N }, () => { const [x, y, z] = arrow3(r); return [x, y * f, z]; });
  s.S = table(s.U); s.total = total(s.S); s.part = s.U.map((u) => share(s.S, u)); s.top = Math.max(1e-9, ...s.part); s.seen = 0; s.pos = 0; s.sum = 0; s.all = triangles(N); s.flash = []; s.hop = Math.max(1, Math.floor(s.all * 0.381966)); while (gcd(s.hop, s.all) > 1) s.hop++;
  const S = s.S, a = Math.sqrt(S[0][0]) || 1e-9, b = S[1][0] / a, c = S[2][0] / a, d = Math.sqrt(Math.max(0, S[1][1] - b * b)), e = d > 1e-7 ? (S[2][1] - b * c) / d : 0; s.L = [[a, 0, 0], [b, d, 0], [c, e, Math.sqrt(Math.max(0, S[2][2] - c * c - e * e))]];
}

export default {
  live: true,
  controls: [
    { id: "size", label: "Points", min: 3, max: 11, step: 0.5, value: 6.5, fmt: (v) => big(count(v)), act: build },
    { id: "flat", label: "Flatten the cloud", min: 0, max: 1, step: 0.01, value: 0, fmt: (v) => `${Math.round(v * 100)}%`, act: build },
    { type: "button", label: "Start the race again", act: build },
  ],
  init(s) { s.yaw = 0.5; s.pitch = 0.32; build(s); },
  draw(g, s) {
    const { w, h } = g, U = s.U, N = U.length, wide = w > 560; if (!s.pointer.down) s.yaw += g.dt * 0.12;
    for (let left = Math.ceil(PACE * g.dt); left > 0 && s.seen < s.all; left--) { const [i, j, k] = nth(s.pos); s.pos = (s.pos + s.hop) % s.all; s.sum += gram3(U[i], U[j], U[k]); s.seen++; if (left % 83 === 1) s.flash.unshift([i, j, k]); }
    s.flash.length = Math.min(s.flash.length, 16); const done = s.seen >= s.all, c = wide ? Math.min(58, w * 0.075, (h * 0.87 - 146) / 3) : Math.min(34, w * 0.1), room = h - 3 * c - 34;
    const R = wide ? Math.min(w * 0.27, h * 0.4) : Math.min(w * 0.42, room * 0.43), cx = wide ? w * 0.32 : w / 2, cy = wide ? h * 0.5 : room / 2 + 4, P = g.view3(cx, cy, R, s.yaw, s.pitch, 5), O = P([0, 0, 0]);
    for (let a = 0; a < 3; a++) { const pts = []; for (let k = 0; k <= 60; k++) { const v = [0, 0, 0]; v[a] = Math.cos((TAU * k) / 60); v[(a + 1) % 3] = Math.sin((TAU * k) / 60); pts.push(P(s.L.map((r) => 1.732 * dot(r, v)))); } g.line(pts, "rgba(243,236,223,.3)", 1.1); }
    if (!done) s.flash.forEach(([i, j, k], n) => { const t = [P(U[i]), P(U[j]), P(U[k])], a = 1 - n / 16; g.fill(t, g.phase(k / N, 0.16 * a)); g.line(t, g.phase(k / N, 0.85 * a), 1.2, true); });
    const small = N > 500; for (let i = 0; i < N; i++) { const p = P(U[i]), q = s.part[i] / s.top, z = g.clamp(0.62 + p[2] * 0.4, 0.15, 1); if (N <= 64) g.line([O, p], g.phase(i / N, 0.22 * z), 1); if (!small) g.glow(p[0], p[1], 5 + 12 * q, i / N, 0.9 * z); g.dot(p[0], p[1], small ? 1.1 : 1.7, small ? g.phase(i / N, z) : `rgba(243,236,223,${z})`); }
    // the shortcut: one three by three table
    const tx = wide ? w * 0.66 : 16, ty = wide ? h * 0.13 : h - 3 * c - 14;
    if (wide) g.text("The shortcut: one small table", tx, ty - 14, { size: 15, color: g.ink });
    s.S.forEach((r, i) => r.forEach((v, j) => { box(g, tx + j * c, ty + i * c, c - 3, c - 3, 5, `rgba(243,236,223,${0.05 + Math.min(0.32, Math.abs(v) * 0.75)})`); if (c > 44) g.text(v.toFixed(2).replace("-0.00", "0.00"), tx + j * c + c / 2 - 2, ty + i * c + c / 2 + 4, { size: 13, mono: true, align: "center", color: g.ink }); }));
    const x = wide ? tx : tx + 3 * c + 16, bw = Math.min(wide ? 3 * c + 20 : 1e3, w - x - 16), y = wide ? ty + 3 * c + 34 : ty + 12, frac = s.all ? s.seen / s.all : 1;
    g.text(wide ? `One pass over ${big(N)} points: done` : `Table: ${big(N)} steps, done`, x, y, { size: 14, color: g.ink }); g.line([[x, y + 12], [x + bw, y + 12]], g.phase(0.75), 4);
    g.text(wide ? "Triangle by triangle:" : `Triangles: ${(100 * frac).toFixed(frac < 0.001 ? 5 : 0)}%`, x, y + 44, { size: 14, color: g.ink }); g.line([[x, y + 56], [x + bw, y + 56]], g.faint, 4); g.line([[x, y + 56], [x + Math.max(1, bw * frac), y + 56]], g.phase(0.05), 4);
    if (wide) { g.text(`${big(s.seen)} of`, x, y + 80, { size: 14 }); g.text(big(s.all), x, y + 100, { size: 14 }); }
  },
  drag(s, g, dx, dy) { s.yaw += dx * 0.01; s.pitch = g.clamp(s.pitch + dy * 0.01, -1.3, 1.3); },
  read: (s) => { const b = (6 * s.sum) / s.U.length ** 3; return [["Total from the small table", s.total.toFixed(6), "still"], ["Total from triangles so far", b.toFixed(6), "moves"], ["Triangles", big(s.all)], ...(s.seen >= s.all ? [["Difference", Math.abs(b - s.total) < 1e-12 ? "below 1e-12" : Math.abs(b - s.total).toExponential(1), "still"]] : [])]; },
  say(s) { const N = s.U.length; if (s.flat > 0.995) return "The cloud is perfectly flat, so every slanted box has zero volume. The small table knew at once: its answer is 0."; if (s.seen >= s.all) return `All ${big(s.all)} triangles visited. The total matches the one the small table gave before the race began.`; return `${big(N)} points make ${big(s.all)} triangles. The small table already has the exact total${(s.all - s.seen) / PACE > 8 ? `; visiting triangles at this pace needs another ${ago((s.all - s.seen) / PACE)}` : ", and the triangles are catching up"}.`; },
};
