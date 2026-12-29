// The five regular solids as circuits. Voltages come from the grounded Laplacian, its determinant counts spanning
// trees, and the shares w·R over all edges add up to corners minus one whatever the weights. Trees by Wilson's walk.
import { current, glide, green, laplacian, reff } from "./_g2.js";
const F = (1 + Math.sqrt(5)) / 2, S = [1, -1], cyc = ([a, b, c]) => [[a, b, c], [c, a, b], [b, c, a]];
const CORNERS = {
  tetrahedron: [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], cube: S.flatMap((a) => S.flatMap((b) => S.map((c) => [a, b, c]))), octahedron: S.flatMap((a) => cyc([a, 0, 0])),
  dodecahedron: [...S.flatMap((a) => S.flatMap((b) => S.map((c) => [a, b, c]))), ...S.flatMap((a) => S.flatMap((b) => cyc([0, a / F, b * F])))], icosahedron: S.flatMap((a) => S.flatMap((b) => cyc([0, a, b * F]))),
};
export function solid(name) { const P = CORNERS[name], d = (p, q) => Math.hypot(...p.map((x, i) => x - q[i])), r = Math.hypot(...P[0]), m = Math.min(...P.slice(1).map((p) => d(P[0], p))), edges = []; P.forEach((p, i) => P.forEach((q, j) => j > i && d(p, q) < m * 1.01 && edges.push([i, j]))); return { points: P.map((p) => p.map((x) => x / r)), edges }; }
export function treeCount(n, edges, w = edges.map(() => 1)) { const M = laplacian(n, edges, w).slice(1).map((r) => r.slice(1)); let det = 1; for (let k = 0; k < n - 1; k++) { det *= M[k][k]; for (let i = k + 1; i < n - 1; i++) { const f = M[i][k] / M[k][k]; for (let j = k; j < n - 1; j++) M[i][j] -= f * M[k][j]; } } return det; }
export const shares = (n, edges, w) => { const K = green(n, edges, w); return edges.map(([a, b], e) => w[e] * reff(K, a, b)); };
export function wilson(n, edges, w, rnd = Math.random) {
  const near = Array.from({ length: n }, () => []); edges.forEach(([a, b], e) => { near[a].push([b, e]); near[b].push([a, e]); }); const inside = new Set([0]), tree = [];
  for (let v = 1; v < n; v++) { const next = {}; for (let u = v; !inside.has(u); u = next[u][0]) { let q = rnd() * near[u].reduce((a, [, e]) => a + w[e], 0), k = 0; while (k < near[u].length - 1 && (q -= w[near[u][k][1]]) > 0) k++; next[u] = near[u][k]; } for (let u = v; !inside.has(u); u = next[u][0]) { inside.add(u); tree.push(next[u][1]); } } return tree;
}
const EDGE = { tetrahedron: "1/2", cube: "7/12", octahedron: "5/12", dodecahedron: "19/30", icosahedron: "11/30" }, equal = (s) => s.w.every((x) => x === 1);
const renew = (s) => { const { points: P, edges: E } = s.shape, n = P.length, K = green(n, E, s.w); s.v = K.map((r) => r[s.a] - r[s.b]); s.R = reff(K, s.a, s.b); s.share = E.map(([a, b], e) => s.w[e] * reff(K, a, b)); };
const load = (s) => { s.shape = solid(s.kind); const { points: P, edges: E } = s.shape; s.w = E.map(() => 1); s.a = 0; s.b = P.reduce((q, p, i) => (p.reduce((t, x, k) => t + x * P[0][k], 0) < P[q].reduce((t, x, k) => t + x * P[0][k], 0) ? i : q), 0); s.trees = Math.round(treeCount(P.length, E)); s.gone = E.map(() => 0); s.tree = null; s.bar = null; s.next = "a"; renew(s); };

export default {
  live: true,
  controls: [
    { id: "kind", type: "choice", label: "Solid", value: "cube", options: Object.keys(CORNERS).map((k) => [k, k[0].toUpperCase() + k.slice(1)]), act: load },
    { type: "button", label: "Grow a random skeleton", act: (s) => { s.tree = wilson(s.shape.points.length, s.shape.edges, s.shape.edges.map(() => 1)); s.grown = 0; } },
    { type: "button", label: "Thicken a random wire", act: (s) => { const thin = s.w.map((x, i) => [x, i]).filter(([x]) => x === 1), [, i] = thin[Math.floor(Math.random() * thin.length)] || [0, 0]; s.w[i] = 6; s.tree = null; renew(s); } }, { type: "button", label: "Equal wires", act: (s) => { s.w.fill(1); s.tree = null; renew(s); } },
  ],
  init(s) { load(s); s.yaw = 0.5; s.pitch = 0.42; s.moved = 0; },
  down(s) { s.moved = 0; }, drag(s, g, dx, dy) { s.moved += Math.abs(dx) + Math.abs(dy); s.yaw += dx * 0.01; s.pitch = g.clamp(s.pitch + dy * 0.008, -1.4, 1.4); },
  up(s) { if (s.moved > 6 || !s.at) return; const d = (p) => Math.hypot(p[0] - s.pointer.x, p[1] - s.pointer.y), i = s.at.reduce((b, p, k) => (d(p) - 8 * p[2] < d(s.at[b]) - 8 * s.at[b][2] ? k : b), 0); if (d(s.at[i]) > 40 || i === s.a || i === s.b) return; s[s.next] = i; s.next = s.next === "a" ? "b" : "a"; s.tree = null; renew(s); s.moved = 9; },
  draw(g, s) {
    const { w, h, ctx } = g, { points: P, edges: E } = s.shape, n = P.length, foot = 74, cy = (h - foot) / 2 + 6; if (!s.pointer.down) s.yaw += g.dt * 0.22; const V = g.view3(w / 2, cy, Math.min(w * 0.4, (h - foot) * 0.43), s.yaw, s.pitch, 4.5), at = (s.at = P.map(V)), lo = s.v[s.b], hi = s.v[s.a], hue = (v) => 0.5 - 0.48 * ((v - lo) / (hi - lo)); if (s.tree) s.grown += g.dt * Math.max(5, n / 2.4);
    const order = E.map((e, i) => [at[e[0]][2] + at[e[1]][2], i]).sort((a, b) => a[0] - b[0]);
    for (const [z, i] of order) { const [a, b] = E[i], A = at[a], B = at[b], near = 0.55 + 0.22 * z, thick = 1.4 + 2 * Math.sqrt(s.w[i] - 1); g.line([A, B], `rgba(200,190,215,${0.16 + 0.3 * near})`, thick);
      if (s.tree) { const k = s.tree.indexOf(i), on = k < 0 ? 0 : g.clamp(s.grown - k); if (on) { const M = [g.lerp(A[0], B[0], on), g.lerp(A[1], B[1], on)]; g.line([A, M], g.phase(0.02, 0.18), 14); g.line([A, M], g.phase(0.02, 0.35), 7); g.line([A, M], g.phase(0.02), 3); if (on < 1) g.glow(...M, 26, 0.02, 1); } continue; }
      const I = s.w[i] * (s.v[a] - s.v[b]), q = Math.abs(I); if (q < 1e-9) continue; const c = ctx.createLinearGradient(A[0], A[1], B[0], B[1]); c.addColorStop(0, g.phase(hue(s.v[a]), 0.25 + 0.7 * near * Math.min(1, q * 2.5))); c.addColorStop(1, g.phase(hue(s.v[b]), 0.25 + 0.7 * near * Math.min(1, q * 2.5))); g.line([A, B], g.phase(hue((s.v[a] + s.v[b]) / 2), 0.1 * near + 0.12 * Math.min(1, q)), thick + 9); g.line([A, B], c, thick + 0.8); s.gone[i] += I * g.dt * 170; current(g, A, B, s.gone[i], hue((s.v[a] + s.v[b]) / 2), Math.min(1, (0.3 + q * 1.6) * (0.4 + near * 0.6)), 5 + 10 * Math.sqrt(q), 19); }
    at.forEach(([x, y, z], i) => { const end = i === s.a || i === s.b; if (!s.tree) g.glow(x, y, end ? 44 : 18, hue(s.v[i]), end ? 1 : 0.6); g.dot(x, y, (end && !s.tree ? 7 : 4) * (1 + 0.15 * z), g.ink); if (end && !s.tree) g.text(i === s.a ? "in" : "out", x, y - 16, { align: "center", color: g.ink, size: 16 }); });
    // Foster's meter: one block per wire, block length = weight × resistance
    const x0 = 16, W = w - 32, y = h - 40, total = n - 1; s.bar = s.share.map((v, i) => glide(s.bar?.[i] ?? v, v, g.dt, 5)); let x = x0; s.bar.forEach((v, i) => { const l = (v / total) * W, hot = s.w[i] > 1; ctx.fillStyle = g.phase(hot ? 0.02 : 0.75, hot ? 0.9 : i % 2 ? 0.45 : 0.6); ctx.fillRect(x + 0.6, y, Math.max(0.5, l - 1.2), 15); x += l; }); g.line([[x0 + W, y - 7], [x0 + W, y + 22]], g.ink, 2); g.line([[x0, y - 7], [x0, y + 22]], g.ink, 2);
    g.text("weight × resistance, one block for each wire", x0, y - 12, { size: 13 }); if (w > 470) g.text(`always ${total}`, x0 + W, y - 12, { size: 14, align: "right", color: g.ink }); g.text("0", x0 + 5, h - 8, { size: 13 }); g.text(String(total), x0 + W - 5, h - 8, { size: 13, align: "right", color: g.ink });
  },
  read: (s) => [["Resistance across an edge", equal(s) ? EDGE[s.kind] : "varies"], ["Loop-free skeletons", s.trees.toLocaleString("en-US")], ["Sum over all wires", s.share.reduce((a, b) => a + b, 0).toFixed(3), "still"], ["Resistance, in to out", s.R.toFixed(4)]],
  say: (s) => s.tree ? `One skeleton out of ${s.trees.toLocaleString("en-US")}. It holds every corner together with no closed loop, using ${s.shape.points.length - 1} wires.` : equal(s) ? `Current spreads through the ${s.kind} from in to out. Tap any corner to move an end. The bar below has a fixed length, one less than the number of corners.` : "Thicker wires take a longer block, and the others together give way by exactly as much. The bar never changes length.",
};
