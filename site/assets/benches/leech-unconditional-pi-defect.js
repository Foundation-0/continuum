// The shadow of all 196,560 shortest Leech vectors on a turning plane, and a roundness test:
// for each direction in the plane, the shell's average of (cosine)^d against the average over a perfect 24-D sphere.
import { leechHalf, project, plane23, sheet, pace, still, label, ease, TAU } from "./_g3.js";
import { phaseRGB } from "../color.js";

export const N = 98280;
// Average of (cosine)^d over the sphere in R^24, d even: 1·3·5…/(24·26·28…).
export function ballMean(d) { let m = 1; for (let k = 0; k < d / 2; k++) m *= (2 * k + 1) / (24 + 2 * k); return m; }
const choose = (n, k) => { let c = 1; for (let i = 0; i < k; i++) c = (c * (n - i)) / (i + 1); return c; };
// Moments of the shadow: coefficients c_j with  mean (cos φ·p + sin φ·q)^d / ballMean = Σ c_j cos^j sin^(d-j).
export function moments(p, q, d) {
  const M = new Float64Array(d + 1), a = 1 / Math.sqrt(32);
  for (let i = 0; i < p.length; i++) { const x = p[i] * a, y = q[i] * a; let t = 1; for (let k = 0; k < d; k++) t *= y;
    if (y > 1e-9 || y < -1e-9) { const r = x / y; for (let j = 0; j <= d; j++) { M[j] += t; t *= r; } } else { t = 1; for (let k = 0; k < d; k++) t *= x; M[d] += t; } }
  return M.map((m, j) => (choose(d, j) * m) / (p.length * ballMean(d)));
}
export const roundness = (C, phi) => { const c = Math.cos(phi), s = Math.sin(phi), d = C.length - 1; let r = 0; for (let j = 0; j <= d; j++) r += C[j] * c ** j * s ** (d - j); return r; };
// How many shell vectors share each inner product with vector number k (values 32, 16, 8, 0 up to sign).
export function kinship(k) { const H = leechHalf(), v = Array.from(H.subarray(24 * k, 24 * k + 24)), X = project(H, v, new Float64Array(N)), c = {}; for (const x of X) { const a = Math.abs(x); c[a] = (c[a] || 0) + 1; } return { v, X, c }; }
const RGB = [0.02, 0.36, 0.55].map((h) => phaseRGB(h).map((c) => c / 255)), BUMP = { 12: 120, 14: 25 };
function pick(s, k) { const K = kinship(k); s.pick = k; s.kind = new Uint8Array(N); K.X.forEach((x, i) => { const a = Math.abs(x); s.kind[i] = a > 15 ? 1 : a > 7 ? 2 : 0; }); s.redo = true; }

export default {
  live: true,
  controls: [
    { id: "d", label: "Power of the roundness test", min: 2, max: 14, step: 2, value: 10 },
    { type: "toggle", id: "spin", label: "Turn through 24 dimensions", value: true },
    { type: "button", label: "Crack it: power 12", act: (s) => s.set("d", 12) },
  ],
  init(s) { const H = leechHalf(), M = [...plane23(1, 5), ...plane23(2, 3)]; s.B = M.map((m) => project(H, m, new Float32Array(N))); s.P = new Float32Array(N); s.Q = new Float32Array(N); s.sky = sheet(); s.pace = pace(1.5, 0.9); s.a = 0.0; s.amp = 0; let k = 0; while (H.slice(24 * k, 24 * k + 23).some((x) => x !== 1) || H[24 * k + 23] !== -3) k++; pick(s, k); }, // the arrow fixed by the 23-fold symmetry
  resize(s) { s.redo = true; },
  down(s, g) { // the light nearest the finger becomes the chosen arrow
    const R = Math.min(g.w, g.h) * 0.355, x = ((s.pointer.x - g.w / 2) / R) * 2.9, y = ((s.pointer.y - g.h / 2) / R) * 2.9; if (Math.hypot(x, y) > 4.6) return; let b = 9e9, k = 0;
    for (let i = 0; i < N; i++) { const e = Math.min(Math.hypot(s.P[i] - x, s.Q[i] - y), Math.hypot(s.P[i] + x, s.Q[i] + y)); if (e < b) { b = e; k = i; } } pick(s, k); },
  draw(g, s) {
    const { w, h } = g, cx = w / 2, cy = h / 2, m = Math.min(w, h), R = m * 0.355, ring = m * 0.435, px = s.pace.k, S = s.sky;
    if (s.spin && !still()) { s.clock = (s.clock || 0) + g.dt / 14; const u = s.clock % 1; s.a = (Math.PI / 2) * (Math.floor(s.clock) + ease(Math.max(0, (u - 0.25) / 0.75))); s.redo = true; }
    if (s.redo || s.last !== s.d) {
      const c = Math.cos(s.a), k = Math.sin(s.a), c2 = Math.cos(s.a), k2 = Math.sin(s.a), [A, B, C, D] = s.B, { P, Q } = s;
      s.pace.time(() => { for (let i = 0; i < N; i++) { P[i] = c * A[i] + k * C[i]; Q[i] = c2 * B[i] + k2 * D[i]; }
      if (s.redo) { S.size(2.5 * R * px, 2.5 * R * px); S.dark(); const o = 1.25 * R * px, f = (R * px) / 2.9, W = [0.02, 0.5, 0.05];
        for (let i = 0; i < N; i++) { const K = s.kind[i], q = RGB[K === 1 ? 0 : K === 2 ? 1 : 2], e = W[K], x = P[i] * f, y = Q[i] * f; if (K) { S.add(o + x, o + y, q[0] * e, q[1] * e, q[2] * e); S.add(o - x, o - y, q[0] * e, q[1] * e, q[2] * e); } else { S.speck(o + x, o + y, q, e); S.speck(o - x, o - y, q, e); } } S.develop(4.2 * (R * px / 320) ** 2); }
      s.C = moments(P, Q, s.d); }); s.redo = false; s.last = s.d; let lo = 9, hi = 0; for (let i = 0; i < 90; i++) { const r = roundness(s.C, (i * Math.PI) / 90); lo = Math.min(lo, r); hi = Math.max(hi, r); } s.off = Math.max(hi - 1, 1 - lo);
    }
    g.ctx.drawImage(S.c, cx - 1.25 * R, cy - 1.25 * R, 2.5 * R, 2.5 * R);
    s.amp += (1 - s.amp) * Math.min(1, g.dt * 5); g.ctx.save(); g.ctx.setLineDash([3, 5]); g.ring(cx, cy, ring, g.dim, 1); g.ctx.restore();
    const pts = []; for (let i = 0; i < 240; i++) { const f = (i * TAU) / 240, r = ring * (1 + (BUMP[s.d] || 120) * (roundness(s.C, f) - 1)); pts.push([cx + r * Math.cos(f), cy + r * Math.sin(f)]); }
    const cracked = s.off > 1e-5; g.line(pts, cracked ? g.phase(0.25) : g.ink, cracked ? 3 : 2, true);
    const p = s.pick, f = R / 2.9; g.glow(cx + s.P[p] * f, cy + s.Q[p] * f, 22, 0.02, 1); g.ring(cx + s.P[p] * f, cy + s.Q[p] * f, 7, g.ink, 1.5);
    label(g, `test power ${s.d}`, 14, 26, { size: 14, color: g.ink });
  },
  read: (s) => [["Out of round at this power", s.off < 1e-5 ? "0 exactly" : `${(100 * s.off).toFixed(2)}%`, s.off < 1e-5 ? "still" : "wrong"], ["Arrows shown", "196,560"], ["At 60° to the ringed one", "4,600"]],
  say: (s) => s.d < 12 ? `This test cannot tell 196,560 arrows from a perfectly smooth sphere. The outer line stays a true circle however you turn it, at every power up to 11. Amber arrows sit at exactly 60° from the ringed one; tap to ring another.` : `At power ${s.d} the disguise fails: the outer line leaves its circle (error drawn ${BUMP[s.d]} times larger). The arrows were never a smooth sphere, only a very good imitation.`,
};
