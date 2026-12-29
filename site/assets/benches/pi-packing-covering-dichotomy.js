// Points on a sphere, caps growing round them until nothing is left bare, and two hands that step
// round a dial by the shape's neighbour angle and by its widest gap. Angles come from the coordinates.
import { sheet, pace, unit, dot, turn, walk, closes, still, label, ease, DEG } from "./_g3.js";
import { PHI } from "../math.js";

const signs = (v) => { let out = [[]]; for (const x of v) out = out.flatMap((p) => (x ? [[...p, x], [...p, -x]] : [[...p, 0]])); return out; }, cyc = (v) => [v, [v[2], v[0], v[1]], [v[1], v[2], v[0]]].flatMap(signs);
export const SHAPES = {
  tetrahedron: [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], octahedron: cyc([1, 0, 0]), cube: signs([1, 1, 1]), icosahedron: cyc([0, 1, PHI]),
  dodecahedron: [...signs([1, 1, 1]), ...cyc([0, 1 / PHI, PHI])], cuboctahedron: cyc([0, 1, 1]) };
for (const k in SHAPES) SHAPES[k] = SHAPES[k].map(unit);
export function angles(V) { // neighbour angle, widest gap, and where the gap is
  let top = -1; for (const a of V) for (const b of V) if (a !== b) top = Math.max(top, dot(a, b));
  let gap = -1, at = null; const n = V.length;
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) for (let k = j + 1; k < n; k++) {
    const p = V[j].map((x, t) => x - V[i][t]), q = V[k].map((x, t) => x - V[i][t]), c = [p[1] * q[2] - p[2] * q[1], p[2] * q[0] - p[0] * q[2], p[0] * q[1] - p[1] * q[0]]; if (Math.hypot(...c) < 1e-9) continue;
    for (const s of [1, -1]) { const u = unit(c.map((x) => s * x)), r = Math.acos(Math.min(1, dot(u, V[i]))); if (r > gap + 1e-9 && V.every((v) => dot(u, v) < Math.cos(r) + 1e-9)) { gap = r; at = u; } } }
  return { near: Math.acos(top), gap, at };
}
const load = (s) => { s.V = SHAPES[s.shape]; s.A = angles(s.V); s.grow = still() ? 1 : 0.34; s.auto = !still(); s.walk = still() ? 30 : 5; if (still()) s.set("cap", 1); };

export default {
  live: true,
  controls: [
    { type: "choice", id: "shape", label: "Shape", value: "icosahedron", act: load, options: [["tetrahedron", "Tetrahedron"], ["cube", "Cube"], ["octahedron", "Octahedron"], ["dodecahedron", "Dodecahedron"], ["icosahedron", "Icosahedron"], ["cuboctahedron", "Cuboctahedron"]] },
    { id: "cap", label: "Size of the caps", min: 0, max: 1, step: 0.001, value: 0.6, fmt: (v) => `${Math.round(100 * v)}%`, act: (s) => { s.auto = false; } },
    { type: "button", label: "Grow the caps again", act: (s) => { s.auto = true; s.grow = 0; } },
  ],
  init(s) { s.yaw = 0.4; s.pitch = 0.45; s.sheet = sheet(); s.pace = pace(1.5); load(s); },
  drag: turn,
  draw(g, s) {
    const { w, h } = g, wide = w > 540, R = wide ? Math.min(w * 0.27, h * 0.41) : Math.min(w * 0.38, h * 0.27), cx = wide ? w * 0.32 : w / 2, cy = wide ? h * 0.5 : R + 24;
    if (s.auto) { s.grow = Math.min(1, s.grow + g.dt / 4.5); const v = ease(s.grow); s.cap = v; if (s.grow >= 1) s.auto = false; queueMicrotask(() => s.set("cap", v)); }
    if (!still()) { s.walk += g.dt * (s.walk < 6 ? 1.6 : 5); if (!s.pointer.down) s.yaw += g.dt * 0.14; }
    const cap = s.cap * s.A.gap, ca = Math.cos(cap), k = s.pace.k, S = s.sheet.size(2 * R * k + 2, 2 * R * k + 2), W = S.W, o = W / 2, r = R * k, d = S.img.data, V3 = g.view3(0, 0, 1, s.yaw, s.pitch, 1e9), P = s.V.map((v) => { const [x, y, z] = V3(v); return [x, -y, z]; }), n = P.length, line = 1.6 / r;
    s.pace.time(() => { d.fill(0); // every pixel of the near side asks for its nearest point
    for (let j = 0, i = 0; j < W; j++) for (let q = 0; q < W; q++, i += 4) {
      const x = (q + 0.5 - o) / r, y = (o - j - 0.5) / r, e = x * x + y * y; if (e > 1) continue; const z = Math.sqrt(1 - e); let m = -1, c = 0, edge = 9;
      for (let t = 0; t < n; t++) { const u = P[t][0] * x + P[t][1] * y + P[t][2] * z; if (u > m) m = u; if (u >= ca) c++; const f = Math.abs(u - ca); if (f < edge) edge = f; }
      const lit = 0.35 + 0.65 * Math.max(0, -0.4 * x + 0.5 * y + 0.77 * z), rim = (1 - z) * (1 - z) * (1 - z), A = Math.min(1, (1 - Math.sqrt(e)) * r);
      if (c) { const l = lit * (0.36 + 0.2 * Math.min(3, c)) + rim * 0.3; d[i] = 215 * l; d[i + 1] = 200 * l; d[i + 2] = 235 * l; } else { const l = 0.17 * lit + rim * 0.4; d[i] = 150 * l; d[i + 1] = 105 * l; d[i + 2] = 185 * l; }
      const sharp = Math.max(0, 1 - edge / (line * Math.max(0.15, Math.sin(cap)))); if (sharp > 0 && s.cap > 0.01) { d[i] += (255 - d[i]) * sharp * 0.7; d[i + 1] += (235 - d[i + 1]) * sharp * 0.7; d[i + 2] += (210 - d[i + 2]) * sharp * 0.7; }
      d[i + 3] = 255 * A;
    } S.show(); }); g.ctx.drawImage(S.c, cx - W / 2 / k, cy - W / 2 / k, W / k, W / k);
    P.forEach(([x, y, z]) => { if (z > 0) { g.glow(cx + x * R, cy - y * R, 14, 0, 0.95); g.dot(cx + x * R, cy - y * R, 2.5, g.ink); } });
    const H = V3(s.A.at), hx = cx + H[0] * R, hy = cy + H[1] * R; if (H[2] > 0) { g.ring(hx, hy, 8 + 2 * Math.sin(g.t * 3), g.phase(0.25), 2); }
    // The two dials.
    const dr = wide ? Math.min(w * 0.14, h * 0.24 - 28) : Math.min(w * 0.19, (h - cy - R - 78) / 2), dials = wide ? [[w * 0.8, h * 0.25], [w * 0.8, h * 0.73]] : [[w * 0.26, h - dr - 34], [w * 0.74, h - dr - 34]];
    [[s.A.near, "neighbour angle"], [s.A.gap, "widest gap"]].forEach(([a, name], i) => { const [x, y] = dials[i], end = closes(a), p = walk(g, x, y, dr, a, end ? s.walk : Math.min(s.walk, 160), { width: end ? 2.2 : 1, alpha: end ? 1 : 0.6 }); g.glow(p[0], p[1], 14, 0, 0.9); g.dot(p[0], p[1], 2.5, g.ink); g.ring(x, y - dr, 5, g.ink, 1.5);
      g.text(`${name}, ${(a * DEG).toFixed(2)}°`, x, y - dr - 14, { size: 13, align: "center" }); g.text(end ? `home after ${end} steps` : "never comes home", x, y + dr + 22, { size: 14, align: "center", color: g.ink }); });
  },
  read: (s) => [["Neighbour angle", `${(s.A.near * DEG).toFixed(3)}°`, closes(s.A.near) ? "still" : "moves"], ["Widest gap", `${(s.A.gap * DEG).toFixed(3)}°`, closes(s.A.gap) ? "still" : "moves"], ["Caps now reach", `${(s.cap * s.A.gap * DEG).toFixed(2)}°`]],
  say(s) { const a = closes(s.A.near), b = closes(s.A.gap), N = s.shape[0].toUpperCase() + s.shape.slice(1);
    if (s.cap < 0.985) return `Caps are growing from the ${s.V.length} corners of the ${s.shape}. The last bare spot, ringed in red, is the direction farthest from every corner.`;
    return a && b ? `${N}: both angles divide the circle evenly, so both hands come home. None of the five Platonic solids can do this.` : a ? `${N}: neighbours sit at a tidy angle, but the widest gap never comes round again, however many steps you take.` : `${N}: neither angle is a fraction of a turn. Both hands wander for ever without landing on home.`; },
};
