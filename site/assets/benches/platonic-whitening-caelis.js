// A cloud X (rows are points), stretched to Y = XA. Whitening replaces Y by Y(YᵀY)^(−1/2).
// The projector P = X(XᵀX)⁻¹Xᵀ is identical before and after any reversible A; XXᵀ is not.
import { again, ease, dot } from "./_g1.js";
const STROKES = [[[0, 0], [0, 2], 17], [[0.13, 2], [1.3, 2], 13], [[0.13, 1.08], [0.95, 1.08], 10]];
export const X = (() => { const P = STROKES.flatMap(([a, b, n]) => Array.from({ length: n }, (_, i) => [a[0] + ((b[0] - a[0]) * i) / (n - 1), a[1] + ((b[1] - a[1]) * i) / (n - 1)])), m = [0, 1].map((k) => P.reduce((t, p) => t + p[k], 0) / P.length); return P.map((p) => [p[0] - m[0], p[1] - m[1]]); })();
export const move = (P, A) => P.map(([x, y]) => [x * A[0][0] + y * A[1][0], x * A[0][1] + y * A[1][1]]);
export const det = (A) => A[0][0] * A[1][1] - A[0][1] * A[1][0];
const cross = (P, Q) => [0, 1].map((i) => [0, 1].map((j) => P.reduce((t, p, k) => t + p[i] * Q[k][j], 0))), norm2 = (M) => M.flat().reduce((t, v) => t + v * v, 0);
export function whiten(P) { const M = cross(P, P), d = det(M), r = Math.sqrt(Math.max(d, 0)), t = Math.sqrt(M[0][0] + M[1][1] + 2 * r); if (!(d > 1e-7)) return null; const R = [[(M[0][0] + r) / t, M[0][1] / t], [M[1][0] / t, (M[1][1] + r) / t]], k = det(R); return move(P, [[R[1][1] / k, -R[0][1] / k], [-R[1][0] / k, R[0][0] / k]]); }
export const whiteGap = (P, Q) => { const a = whiten(P), b = whiten(Q); return a && b ? 4 - 2 * norm2(cross(a, b)) : NaN; }; // ‖P(X) − P(Y)‖²
export const rawGap = (P, Q) => norm2(cross(P, P)) + norm2(cross(Q, Q)) - 2 * norm2(cross(P, Q)); // ‖XXᵀ − YYᵀ‖²
const to = (A) => (s) => { s.goal = A; }, N = X.length, HOME = [[1, 0], [0, 1]], W0 = whiten(X);

export default {
  touch: "none",
  controls: [
    { type: "button", label: "Slant", act: to([[1, -1.5], [0, 1]]) }, { type: "button", label: "Stretch", act: to([[2, 0], [0, 2 / 3]]) }, { type: "button", label: "Turn", act: to([[0.6, 0.8], [-0.8, 0.6]]) },
    { type: "button", label: "Mirror", act: to([[1, 0], [0, -1]]) }, { type: "button", label: "Crush to a line", act: to([[1.1, 0.35], [0.55, 0.175]]) }, { type: "button", label: "Put it back", act: to(HOME) },
  ],
  init(s) { s.A = [[1.35, 0.1], [0.75, 0.42]]; s.goal = null; },
  draw(g, s) {
    const { w, h } = g, wide = w > h * 0.95, pw = wide ? w / 2 : w, ph = wide ? h : h / 2;
    if (s.goal) { let busy = false; s.A = s.A.map((r, i) => r.map((v, j) => { const x = ease(v, s.goal[i][j], g.dt, 5); if (x !== s.goal[i][j]) busy = true; return x; })); if (busy) again(s); else s.goal = null; }
    const Y = move(X, s.A), W = whiten(Y), d = det(s.A); s.d = d; s.raw = rawGap(X, Y); s.white = whiteGap(X, Y); s.gone = !W;
    const c1 = [pw / 2, ph / 2 + 10], c2 = wide ? [w * 0.75, ph / 2 + 10] : [w / 2, ph * 1.5 + 10], k = Math.min(pw * 0.27, ph * 0.255); s.geo = [c1, k];
    const letter = (P, [cx, cy], u, ghost) => { let i = 0; const at = P.map(([x, y]) => [cx + x * u, cy - y * u]); for (const [, , n] of STROKES) { const seg = at.slice(i, i + n); if (ghost) g.line(seg, "rgba(243,236,223,.2)", 2); else for (let j = 1; j < n; j++) g.line([seg[j - 1], seg[j]], g.phase((i + j) / N, 0.55), 4); i += n; } if (!ghost) at.forEach(([x, y], j) => { g.glow(x, y, 15, j / N, 0.75); g.dot(x, y, 2.4, g.ink); }); };
    if (wide) g.line([[w / 2, 24], [w / 2, h - 24]], g.faint, 1); else g.line([[24, h / 2], [w - 24, h / 2]], g.faint, 1);
    g.ctx.save(); g.ctx.beginPath(); g.ctx.rect(0, 0, wide ? w / 2 - 1 : w, wide ? h : h / 2 - 1); g.ctx.clip();
    // a grid carried along by the stretch
    for (let i = -3; i <= 3; i++) for (const L of [[[i, -3], [i, 3]], [[-3, i], [3, i]]]) { const q = move(L.map((p) => [p[0] / 2, p[1] / 2]), s.A); g.line(q.map(([x, y]) => [c1[0] + x * k, c1[1] - y * k]), "rgba(200,190,215,.12)", 1); }
    letter(X, c1, k, true); letter(Y, c1, k); g.ctx.restore();
    s.tips = s.A.map(([x, y]) => [c1[0] + x * k * 1.15, c1[1] - y * k * 1.15]); s.tips.forEach(([x, y]) => { g.arrow(c1[0], c1[1], x, y, g.ink, 1.6, 9); g.dot(x, y, 7, g.ground); g.ring(x, y, 9, g.ink, 2); });
    const u = k * Math.sqrt(N) * 0.62; letter(W0, c2, u, true); if (W) letter(W, c2, u); else g.text("Nothing left to clean", c2[0], c2[1] + ph * 0.34, { size: 15, align: "center", color: g.ink });
    g.text("The cloud", c1[0], 24, { size: 16, align: "center", color: g.ink }); g.text(pw < 230 ? "Whitened" : "The same cloud, whitened", c2[0], wide ? 24 : h / 2 + 24, { size: 16, align: "center", color: g.ink });
    g.text(d < -1e-6 ? "mirrored" : "faint: the original", c1[0], ph - 12, { size: 13, align: "center", color: d < -1e-6 ? g.phase(0.25) : g.dim }); g.text(pw < 230 ? "faint: the original" : "faint: the original, whitened", c2[0], h - 12, { size: 13, align: "center" });
  },
  down(s) { s.hold = -1; let best = 60; (s.tips || []).forEach(([x, y], i) => { const d = Math.hypot(x - s.pointer.x, y - s.pointer.y); if (d < best) { best = d; s.hold = i; } }); },
  drag(s, g) { if (!(s.hold >= 0)) return; const [[cx, cy], k] = s.geo, r = 1.9; s.goal = null; s.A[s.hold] = [g.clamp((s.pointer.x - cx) / k / 1.15, -r, r), g.clamp((cy - s.pointer.y) / k / 1.15, -r, r)]; },
  read: (s) => [["Change in lengths and angles", Math.abs(s.raw) < 1e-6 ? "0" : s.raw.toFixed(1), Math.abs(s.raw) < 1e-6 ? "still" : "moves"], ["Change after whitening", s.gone ? "undefined" : Math.abs(s.white) < 1e-6 ? "0" : s.white.toFixed(6), s.gone ? "wrong" : "still"], ["Signed area scale", s.d.toFixed(3), s.d < -1e-6 ? "wrong" : ""]],
  say: (s) => s.gone ? "Now the cloud is a line. No reversible stretch does this, and whitening has nothing to divide by." : Math.abs(s.raw) < 1e-6 ? (s.d < 0 ? "A mirror image. Every length and angle is unchanged, and whitening sees nothing either. Only the signed area noticed." : Math.abs(s.A[0][0] - 1) < 1e-6 ? "The original cloud. Pull either handle to stretch it, and keep an eye on the right side." : "A pure turn. Every length and angle is unchanged.") : s.d < 0 ? "Stretched and mirrored. After whitening only a turn or a flip remains: the stretch has left no trace." : "You have stretched the cloud, and its lengths and angles show it. After whitening it is the same F again, at most turned: the stretch has left no trace.",
};
