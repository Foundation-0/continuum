// The three-number map (x, y, z) -> (y, z, yz - x) behind a chain grown by 1 -> 10, 0 -> 1.
// Every point of an orbit lies on one surface x² + y² + z² - xyz - 4 = V², drawn as glass by marching tetrahedra.
import { sheet, camera, pace, turn, still, label } from "./_g3.js";

export const next = ([x, y, z]) => [y, z, y * z - x];
export const kept = ([x, y, z]) => x * x + y * y + z * z - x * y * z - 4;
export const start = (E, V) => [E, E - V, E * (E - V) - 2];
export const doomed = ([x, y, z]) => 2 <= y && y < z && z < y * z - x;
export const word = (n) => { let w = "1"; for (let i = 0; i < n; i++) w = w.replace(/./g, (c) => (c === "1" ? "10" : "1")); return w; };
const TETS = [[0, 5, 1, 6], [0, 1, 2, 6], [0, 2, 3, 6], [0, 3, 7, 6], [0, 7, 4, 6], [0, 4, 5, 6]], BOX = 3.2, N = 40, FAR = 4.35;
export function surface(level) { // triangles of kept = level inside the box
  const f = [], q = (i) => -BOX + (2 * BOX * i) / N, id = (i, j, k) => (i * (N + 1) + j) * (N + 1) + k, pos = [], nor = [], C = [[0, 0, 0], [1, 0, 0], [1, 1, 0], [0, 1, 0], [0, 0, 1], [1, 0, 1], [1, 1, 1], [0, 1, 1]];
  for (let i = 0; i <= N; i++) for (let j = 0; j <= N; j++) for (let k = 0; k <= N; k++) f.push(kept([q(i), q(j), q(k)]) - level - 1e-7);
  const put = (a, b) => { const u = a[3] / (a[3] - b[3]), x = a[0] + u * (b[0] - a[0]), y = a[1] + u * (b[1] - a[1]), z = a[2] + u * (b[2] - a[2]); pos.push(x, y, z); nor.push(2 * x - y * z, 2 * y - x * z, 2 * z - x * y); };
  for (let i = 0; i < N; i++) for (let j = 0; j < N; j++) for (let k = 0; k < N; k++) {
    const v = C.map(([a, b, c]) => [q(i + a), q(j + b), q(k + c), f[id(i + a, j + b, k + c)]]); let s = 0; for (const p of v) s += p[3] > 0; if (s === 0 || s === 8 || Math.hypot(...v[0].slice(0, 3)) > FAR) continue;
    for (const t of TETS) { const I = t.filter((c) => v[c][3] <= 0).map((c) => v[c]), O = t.filter((c) => v[c][3] > 0).map((c) => v[c]); if (!I.length || !O.length) continue;
      if (I.length === 1) for (const o of O) put(I[0], o); else if (O.length === 1) for (const a of I) put(a, O[0]); else { put(I[0], O[0]); put(I[0], O[1]); put(I[1], O[0]); put(I[1], O[0]); put(I[0], O[1]); put(I[1], O[1]); } } }
  return { pos: Float32Array.from(pos), nor: Float32Array.from(nor), tri: Uint32Array.from({ length: pos.length / 3 }, (_, i) => i) };
}
function restart(s) { s.path = [start(s.E, s.V)]; s.beat = 0; s.gone = -1; s.out = false; if (still()) for (let i = 0; i < 200; i++) step(s); }
function step(s) { const p = s.path[s.path.length - 1]; if (s.gone < 0 && doomed(p)) s.gone = s.path.length - 1; if (Math.abs(p[2]) > 1e5 || s.path.length > 900) { s.out = true; return; } s.path.push(next(p)); }

export default {
  live: true,
  controls: [
    { id: "E", label: "Energy of the electron", min: -2.2, max: 2.2, step: 0.01, value: 0.83, act: restart },
    { id: "V", label: "Strength of the chain's pattern", min: 0, max: 1.5, step: 0.01, value: 0, act: restart },
    { type: "button", label: "Trapped, V = 0", act: (s) => { s.set("E", 0.83); s.set("V", 0); restart(s); } },
    { type: "button", label: "Escaping, V = 0.4", act: (s) => { s.set("E", 0.7); s.set("V", 0.4); restart(s); } },
  ],
  init(s) { s.yaw = 0.7; s.pitch = 0.42; s.sh = sheet(); s.pace = pace(1.5); restart(s); if (!still()) for (let i = 0; i < 60; i++) step(s); },
  drag: turn,
  draw(g, s) {
    const { w, h } = g, strip = 74, H = h - strip, R = Math.min(w * 0.5, H * 0.5), cx = w / 2, cy = H / 2 + 4, scale = R / 4.45, k = s.pace.k;
    if (s.level !== s.V) { s.level = s.V; s.M = surface(s.V * s.V); s.P = new Float32Array(s.M.pos.length); s.Q = new Float32Array(s.M.pos.length); }
    if (!still()) { if (!s.pointer.down) s.yaw += g.dt * 0.13; s.beat += g.dt * Math.min(14, 2.2 + s.path.length * 0.12); while (s.beat > 1) { s.beat--; if (!s.out) step(s); else if ((s.wait = (s.wait || 0) + 1) > 45) { s.wait = 0; restart(s); } } }
    const S = s.sh.size(2 * R * k, 2 * R * k), cam = { cx, cy, scale, yaw: s.yaw, pitch: s.pitch, persp: 13 }; S.wipe(); s.pace.time(() => { camera(s.M.pos, s.M.nor, { ...cam, cx: R * k, cy: R * k, scale: scale * k }, s.P, s.Q);
    const p = s.M.pos, thread = (a) => Math.max(0, 1 - Math.abs(a * 2 - Math.round(a * 2)) * 26); // fine lines every half unit along x, y and z
    S.mesh(s.P, s.Q, null, s.M.tri, (x, y, z, _, o, u, v, w, A, B, C) => { const n = Math.abs(z), rim = (1 - n) ** 2, f = Math.max(0, (-0.4 * x + 0.6 * y + 0.68 * z) * (z < 0 ? -1 : 1)), sp = f > 0.85 ? f ** 30 : 0, q = (k) => u * p[3 * A + k] + v * p[3 * B + k] + w * p[3 * C + k], l = Math.max(thread(q(0)), thread(q(1)), thread(q(2)));
      o[0] = 190 + 60 * sp; o[1] = 178 + 70 * sp; o[2] = 224 + 30 * sp; o[3] = 255 * Math.min(0.96, 0.05 + 0.13 * f + 0.6 * rim + 0.7 * sp + 0.24 * l) * g.clamp((4.15 - Math.hypot(q(0), q(1), q(2))) / 0.5); });
    S.show(); }); const V = g.view3(cx, cy, scale, s.yaw, s.pitch, 13), L = s.path.length, front = [], draw = ([p, i]) => { const old = Math.max(0.3, 1 - (L - 1 - i) / 260); g.glow(p[0], p[1], i === L - 1 ? 30 : 9.5, s.gone >= 0 && i >= s.gone ? 0.25 : 0, (i === L - 1 ? 1 : 0.8 * old) * (p.near ? 1 : 0.45)); };
    s.path.forEach((q, i) => { if (Math.hypot(...q) > FAR) return; const p = V(q), x = Math.round((p[0] - cx + R) * k), y = Math.round((p[1] - cy + R) * k); p.near = p[2] > (S.z[y * S.W + x] ?? -1e9) - 0.12; p.near ? front.push([p, i]) : draw([p, i]); });
    g.ctx.drawImage(S.c, cx - R, cy - R, 2 * R, 2 * R); front.forEach(draw);
    const tail = s.path.slice(-7).filter((q) => Math.max(...q.map(Math.abs)) < 6).map((q) => V(q)); g.line(tail, "rgba(243,236,223,.35)", 1);
    // The chain itself, grown one round per hop until it no longer fits.
    const n = Math.min(L - 1, 60), W = word(Math.min(n, 9)), y = h - 44, tw = (w - 32) / Math.max(W.length, 13), x0 = (w - tw * W.length) / 2;
    [...W].forEach((c, i) => { g.ctx.fillStyle = c === "1" ? g.phase(0, 0.9) : g.phase(0.5, 0.75); g.ctx.fillRect(x0 + i * tw, y + (c === "1" ? 0 : 9), Math.max(1, tw - (tw > 6 ? 2 : 1)), c === "1" ? 18 : 9); });
    label(g, n > 9 ? `the chain after 9 rounds; round ${L - 1} is far longer` : `the chain after ${n} ${n === 1 ? "round" : "rounds"}: ${W.length} tiles`, w / 2, h - 9, { size: 13, align: "center" });
  },
  read: (s) => { const p = s.path[s.path.length - 1], big = Math.max(...p.map(Math.abs)); return [["Hops so far", s.path.length - 1], ["Three numbers now", big > 9999 ? "over 10,000" : p.map((x) => x.toFixed(2).replace("-", "−")).join(", ")], ["The number that never moves", (big < 500 ? Math.abs(kept(p)) : s.V * s.V).toFixed(4), "still"]]; },
  say: (s) => s.gone >= 0 ? `At hop ${s.gone} the numbers entered the region with no way back. From there they can only grow, yet the point still never leaves the surface.` : Math.max(...s.path[s.path.length - 1].map(Math.abs)) > 6 ? "The point has slipped out through a neck and its numbers are exploding. Even now the one combination has not moved at all." : s.V === 0 ? "Each hop is one more round of growing the chain. The numbers jump about without settling, but every one of them lands on this same glass surface." : `The chain now has a pattern of strength ${s.V.toFixed(2)}, and the corners of the glass have opened into necks. Points may slip out through them, but only along the surface.`,
};
