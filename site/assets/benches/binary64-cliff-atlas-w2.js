// A rain of real 4×4 tables placed by their exact distance from the edge (smallest eigenvalue). Three double-precision
// routines vote; a guard trusts them only outside a proven blur, and otherwise uses whole numbers.
import { cholesky, exactPositive, jacobi, still } from "./_g4.js";
const H = [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]], U = 2 ** -53, N = 4;
// 4·A as a whole-number table with the four eigenvalue weights mu4.
export const build = (mu4) => H.map((_, i) => H.map((_, j) => H.reduce((t, h, k) => t + mu4[k] * BigInt(h[i] * h[j]), 0n) / 4n));
export const unpack = (t) => { const A = H.map(() => []); let k = 0; for (let i = 0; i < 4; i++) for (let j = 0; j <= i; j++) A[i][j] = A[j][i] = BigInt(t[k++]); return A; };
export const halfBlur = (A) => 8 * (N + 2) * U * A.reduce((t, r, i) => t + r[i], 0);
const elimination = (A0) => { const A = A0.map((r) => r.slice()); for (let k = 0; k < 4; k++) { if (!(A[k][k] > 0)) return false; for (let i = k + 1; i < 4; i++) { const f = A[i][k] / A[k][k]; for (let j = k; j < 4; j++) A[i][j] -= f * A[k][j]; } } return true; };
export function judge(big) { // big: 4·A in whole numbers, every entry below 2^53
  const A = big.map((r) => r.map((x) => Number(x) / 4)), e = jacobi(A), at = e.values.indexOf(Math.min(...e.values)), v = e.vectors[at];
  const votes = [cholesky(A).ok, elimination(A), e.values[at] > 0], majority = votes.filter(Boolean).length >= 2, alpha = halfBlur(A);
  let q = 0, bound = 0; for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) { q += v[i] * A[i][j] * v[j]; bound += Math.abs(v[i] * A[i][j] * v[j]); }
  const safe = cholesky(A.map((r, i) => r.map((x, j) => (i === j ? x - alpha : x)))).ok, broken = q < -16 * (N + 2) * U * bound;
  return { votes, majority, alpha, exactUsed: !safe && !broken, guard: safe ? true : broken ? false : exactPositive(big), truth: exactPositive(big) };
}
// Smallest eigenvalue of big/4 when it is tiny beside the other three: exact determinant over their product.
export function smallest(big) {
  const M = big.map((r) => r.slice()); let prev = 1n;
  for (let k = 0; k < 3; k++) { if (M[k][k] === 0n) return NaN; for (let i = k + 1; i < 4; i++) for (let j = k + 1; j < 4; j++) M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) / prev; prev = M[k][k]; }
  const v = jacobi(big.map((r) => r.map(Number))).values.sort((x, y) => x - y); return Number(M[3][3]) / v[3] / v[2] / v[1] / 4;
}
export function sample(size, u, rnd = Math.random) { // u in (-1,1) is the place on the squeezed axis
  const mu = [(0.6 + 0.35 * rnd()) * 2 ** size, 2 ** (size * (0.45 + 0.15 * rnd())), 2 ** (size * (0.45 + 0.15 * rnd())), 0].map((x) => 4n * BigInt(Math.round(x))), A = build(mu);
  for (let i = 0; i < 4; i++) for (let j = 0; j <= i; j++) { A[i][j] += BigInt(Math.round((rnd() - 0.5) * 9000)); A[j][i] = A[i][j]; }
  const k = BigInt(Math.round(toDelta(u) - smallest(A))); H.forEach((r, i) => r.forEach((_, j) => { A[i][j] += k * BigInt(H[3][i] * H[3][j]); }));
  return { big: A, delta: smallest(A) };
}
const REACH = Math.asinh(16 * 4096), toDelta = (u) => Math.sinh(u * REACH) / 16, toU = (d) => Math.asinh(16 * d) / REACH, BINS = 56, KEEP = 900;
const add = (s, u) => { const m = sample(s.size, u), j = judge(m.big); return { ...j, u: toU(m.delta), delta: m.delta, y: 0 }; };
const land = (s, d) => { s.done.push(d); if (s.done.length > KEEP) s.done.shift(); s.total++; s.wrong += d.majority !== d.truth; s.missed += d.guard !== d.truth; s.exact += d.exactUsed; };
const restart = (s) => { Object.assign(s, { done: [], fall: [], total: 0, wrong: 0, missed: 0, exact: 0 }); for (let i = 0; i < 520; i++) land(s, add(s, (i % 5 ? 0.98 : 0.13) * (2 * Math.random() - 1))); s.blur = toU(s.done.reduce((t, d) => t + d.alpha, 0) / s.done.length); };

export default {
  live: true,
  controls: [
    { id: "size", label: "Size of the numbers in the table", min: 40, max: 53, step: 1, value: 53, fmt: (v) => `about ${Math.round(v * 0.301) + 1} digits`, act: restart },
    { type: "button", label: "Rain on the edge", act: (s) => { s.aim = 0; s.burst = 90; } }, { type: "button", label: "Start again", act: restart },
  ],
  init(s) { s.clock = 0; s.burst = 0; restart(s); },
  down(s, g) { s.aim = g.clamp((s.pointer.x / g.w) * 2 - 1, -0.95, 0.95); s.burst = 30; },
  drag(s, g) { s.aim = g.clamp((s.pointer.x / g.w) * 2 - 1, -0.95, 0.95); s.burst = Math.max(s.burst, 6); },
  draw(g, s) {
    const { w, h } = g, X = (u) => w / 2 + u * (w / 2 - 8), top = 58, mid = h * 0.56, foot = h - 34, cell = (w - 16) / BINS;
    if (still()) { for (; s.burst > 0; s.burst--) land(s, add(s, g.clamp(s.aim + 0.16 * (Math.random() - 0.5), -0.98, 0.98))); s.clock = -1; }
    s.clock += g.dt; const gap = s.burst > 0 ? 0.025 : 0.13;
    while (s.clock > gap) { s.clock -= gap; s.fall.push(add(s, s.burst > 0 ? g.clamp(s.aim + 0.16 * (Math.random() - 0.5), -0.98, 0.98) : 1.96 * Math.random() - 0.98)); if (s.burst > 0) s.burst--; }
    const fog = g.ctx.createLinearGradient(X(-s.blur * 1.25), 0, X(s.blur * 1.25), 0); fog.addColorStop(0, "rgba(150,140,190,0)"); fog.addColorStop(0.16, "rgba(150,140,190,.2)"); fog.addColorStop(0.5, "rgba(170,160,205,.27)"); fog.addColorStop(0.84, "rgba(150,140,190,.2)"); fog.addColorStop(1, "rgba(150,140,190,0)");
    g.ctx.fillStyle = fog; g.ctx.fillRect(X(-s.blur * 1.25), 30, X(s.blur * 1.25) - X(-s.blur * 1.25), h - 60);
    g.dash([X(0), 34], [X(0), foot], "rgba(243,236,223,.4)");
    const up = Array(BINS).fill(0), down = Array(BINS).fill(0), bin = (d) => g.clamp(Math.floor(((d.u + 1) / 2) * BINS), 0, BINS - 1), most = Array(BINS).fill(0); for (const d of s.done) most[bin(d)]++;
    const step = Math.min(cell * 0.92, (mid - top - 46) / Math.max(1, ...most), (foot - mid - 34) / Math.max(1, ...most)), rad = Math.max(1, Math.min(cell, step * 1.6) * 0.4), wrong = [];
    for (const d of s.done) {
      const b = bin(d), x = 8 + (b + 0.5) * cell, a = mid - 5 - (up[b]++ + 0.5) * step, z = mid + 5 + (down[b]++ + 0.5) * step, hue = d.truth ? 0.75 : 0;
      if (d.majority === d.truth) g.dot(x, a, rad, g.phase(hue, 0.85)); else wrong.push([x, a]);
      if (d.guard !== d.truth) wrong.push([x, z]); else if (d.exactUsed) g.ring(x, z, rad * 0.9, g.phase(hue, 0.95), 1); else g.dot(x, z, rad * 0.9, g.phase(hue, 0.55));
    }
    for (const [x, y] of wrong) { g.glow(x, y, 16, 0.25, 1); g.dot(x, y, rad + 0.6, g.phase(0.25)); g.dot(x, y, rad * 0.45, g.ink); }
    g.line([[0, mid], [w, mid]], "rgba(243,236,223,.7)", 1);
    s.fall = s.fall.filter((d) => { d.v = (d.v || 60) + 900 * g.dt; d.y += d.v * g.dt; const x = X(d.u), y = 26 + d.y, hit = d.majority !== d.truth ? 0.25 : d.truth ? 0.75 : 0; if (y > mid - 8 - most[bin(d)] * step) { land(s, d); return false; } g.line([[x, y - d.v * 0.05], [x, y]], g.phase(hit, 0.5), 1.2); g.glow(x, y, 9, hit, 0.9); return true; });
    g.text("Unstable", 10, 20, { color: g.phase(0), size: 15 }); g.text("Stable", w - 10, 20, { color: g.phase(0.75), size: 15, align: "right" }); g.text("The blur", X(0), 20, { color: g.ink, size: 15, align: "center" });
    g.text("Majority of three", 10, 46, { color: g.ink }); g.text("The guard", 10, foot - 2, { color: g.ink });
    if (w > 520) g.text("rings were rechecked in whole numbers", w - 10, foot - 2, { align: "right", size: 13 }); g.text("Far from the edge", 10, h - 10, { size: 13 }); g.text("Far from the edge", w - 10, h - 10, { size: 13, align: "right" }); g.text("Edge", X(0), h - 10, { size: 13, align: "center" });
  },
  read: (s) => [["Tables judged", s.total], ["Majority wrong", s.wrong, s.wrong ? "wrong" : "still"], ["Guard wrong", s.missed, s.missed ? "wrong" : "still"], ["Needed exact check", `${((100 * s.exact) / s.total).toFixed(0)}%`]],
  say: (s) => s.wrong ? `Pink marks are tables where at least two of three ordinary methods gave the wrong verdict, ${s.wrong} so far. The guard, mirrored below, treats anything in the blur as unknown and redoes it exactly.` : "With smaller numbers the blur shrinks, and the three ordinary methods have not been caught out yet. Tap near the edge to rain tables on it.",
};
