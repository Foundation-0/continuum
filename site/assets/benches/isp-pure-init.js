// Everywhere an arrow v can reach: all mixes of v, Tv, T²v. The box they span has volume
// det[v, Tv, T²v]: −v₂³ for the push-along rule J₃, 2v₀v₁v₂ for diag(1, 2, 3). Zero means a room.
import { seeded, toward, still } from "./_g5.js";
export const RULES = { push: ([a, b, c]) => [b, c, 0], stretch: ([a, b, c]) => [a, 2 * b, 3 * c], turn: ([a, b]) => [-b, a, 0] };
export const det3 = (a, b, c) => a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0]);
export const orbit = (rule, v) => { const T = RULES[rule], a = T(v); return [v, a, T(a)]; };
export const boxVolume = (rule, v) => det3(...orbit(rule, v));
export const rank = (rule, v) => { const z = (x) => Math.abs(x) < 1e-9; return rule === "push" ? (!z(v[2]) ? 3 : !z(v[1]) ? 2 : !z(v[0]) ? 1 : 0) : v.filter((x) => !z(x)).length; };

const N = 520, SNAP = 0.09, R = seeded(5), CLOUD = Array.from({ length: N }, () => [2 * R() - 1, 2 * R() - 1, 2 * R() - 1, R()]);
// Axes on screen: coordinate 0 to the right, 1 into depth, 2 up.
const P3 = ([a, b, c]) => [a, c, -b], names = ["first", "second", "third"];
const aim = (v) => (s) => { s.goal = [...v]; };
const view = (s, g) => g.view3(g.w * 0.5, g.h * 0.54, Math.min(g.w * 0.25, g.h * 0.3), s.yaw, 0.42, 7);
export default {
  live: true, touch: "none",
  controls: [
    { id: "rule", type: "choice", label: "The rule", value: "push", options: [["push", "Push along"], ["stretch", "Stretch each axis"]], act: (s) => aim(s.rule === "push" ? [0.5, 0.6, 0.9] : [0.75, 0.42, 0.14])(s) },
    { type: "button", label: "Lay it on a wall", act: (s) => aim(s.rule === "push" ? [0.45, 0.95, 0] : [0.9, 0, 0.14])(s) },
    { type: "button", label: "Lay it on an axis", act: aim([1.1, 0, 0]) },
    { type: "button", label: "Lift it off", act: (s) => aim(s.rule === "push" ? [0.5, 0.6, 0.85] : [0.75, 0.42, 0.14])(s) },
  ],
  init(s) { s.v = [0.5, 0.6, 0.9]; s.goal = [...s.v]; s.yaw = -0.55; s.u = 0; },
  down(s, g) { const q = view(s, g)(P3(s.v)); s.hold = Math.hypot(q[0] - s.pointer.x, q[1] - s.pointer.y) < 46; s.free = [...s.v]; },
  drag(s, g, dx, dy) {
    if (!s.hold) { s.yaw += dx * 0.008; return; }
    // Move the tip in the plane of the screen: right stays level, up is the third coordinate.
    const k = Math.min(g.w * 0.25, g.h * 0.3), a = (dx / k) * Math.cos(s.yaw), b = (dx / k) * Math.sin(s.yaw); s.free[0] += a; s.free[1] += b; s.free[2] -= dy / k;
    s.free = s.free.map((x) => g.clamp(x, -1.25, 1.25)); s.v = s.free.map((x) => (Math.abs(x) < SNAP ? 0 : x)); s.goal = [...s.v];
  },
  draw(g, s) {
    s.v = s.v.map((x, i) => (Math.abs(x - s.goal[i]) < 4e-3 ? s.goal[i] : toward(x, s.goal[i], g.dt, 5))); if (!s.pointer.down) s.yaw += still() ? 0 : g.dt * 0.12;
    const at = view(s, g), X = (p) => at(P3(p)), O = [0, 0, 0], [a, b, c] = (s.o = orbit(s.rule, s.v)), r = (s.r = rank(s.rule, s.v)), { ctx } = g, L = 1.45;
    // Rooms: glass sheets and rails that light up when the arrow lies inside.
    const walls = s.rule === "push" ? [2] : [0, 1, 2], rails = s.rule === "push" ? [0] : [0, 1, 2], e = (i, x) => O.map((_, j) => (j === i ? x : 0)), add = (p, q) => p.map((x, i) => x + q[i]), inside = (i) => Math.abs(s.v[i]) < 1e-9;
    for (const i of walls) { const [j, k] = [0, 1, 2].filter((x) => x !== i), on = inside(i) && r === 2, sheet = [[1, 1], [1, -1], [-1, -1], [-1, 1]].map(([p, q]) => X(add(e(j, p * L), e(k, q * L)))); g.fill(sheet, on ? "rgba(243,236,223,.1)" : "rgba(200,190,215,.03)"); g.line(sheet, on ? g.ink : "rgba(200,190,215,.25)", on ? 1.8 : 1, true);
      for (let t = -4; t <= 4; t++) { const q = (t / 5) * L; g.line([X(add(e(j, -L), e(k, q))), X(add(e(j, L), e(k, q)))], "rgba(200,190,215,.09)", 1); g.line([X(add(e(k, -L), e(j, q))), X(add(e(k, L), e(j, q)))], "rgba(200,190,215,.09)", 1); } }
    for (const i of [0, 1, 2]) { const rail = rails.includes(i), on = r === 1 && !inside(i); g.line([X(e(i, -L)), X(e(i, L))], on ? g.ink : rail ? "rgba(243,236,223,.45)" : "rgba(200,190,215,.16)", on ? 2.6 : 1.2); }
    // The cloud: v, Tv and T²v mixed in every proportion.
    for (const [p, q, w, f] of CLOUD) { const t = g.t * (0.25 + 0.5 * f) + 9 * f, x = [Math.sin(p * 5 + t), Math.sin(q * 5 + t * 0.8), Math.sin(w * 5 - t * 0.7)], z = O.map((_, i) => x[0] * a[i] + x[1] * b[i] + x[2] * c[i]); if (z.some((v) => Math.abs(v) > 1.75)) continue; const [X0, Y0, D] = X(z); g.glow(X0, Y0, 9 + 3 * D, r === 3 ? 0.58 : r === 2 ? 0.75 : 0.02, 0.85); }
    const K = [O, a, add(a, b), b].map((p) => [p, add(p, c)]); if (r === 3) for (let i = 0; i < 4; i++) { const n = (i + 1) % 4; g.line([X(K[i][0]), X(K[n][0])], "rgba(243,236,223,.45)", 1.2); g.line([X(K[i][1]), X(K[n][1])], "rgba(243,236,223,.45)", 1.2); g.line([X(K[i][0]), X(K[i][1])], "rgba(243,236,223,.45)", 1.2); } else if (r === 2) g.line(K.map((x) => X(x[0])), "rgba(243,236,223,.45)", 1.2, true);
    const o = X(O); [c, b, a].forEach((v, i) => { const q = X(v); if (Math.hypot(q[0] - o[0], q[1] - o[1]) > 3) g.arrow(o[0], o[1], q[0], q[1], i === 2 ? g.ink : "rgba(243,236,223,.75)", i === 2 ? 4 : 2, i === 2 ? 15 : 10); });
    const tag = (t, v, big) => { const q = X(v); if (Math.hypot(q[0] - o[0], q[1] - o[1]) < 16) return; g.text(t, g.clamp(q[0] + 10, 6, g.w - 90), g.clamp(q[1] - 9, 16, g.h - 8), { size: 14, color: big ? g.ink : g.dim, weight: big ? 600 : 400 }); };
    const same = (p, q) => Math.hypot(...p.map((x, i) => x - q[i])) < 0.12; if (!same(b, c) && !same(a, c)) tag("after 2 moves", c); if (!same(a, b)) tag("after 1 move", b); const q = X(s.v); g.ring(q[0], q[1], s.hold && s.pointer.down ? 18 : 13, g.ink, 1.4); tag("drag me", a, true);
    s.vol = boxVolume(s.rule, s.v);
  },
  read: (s) => [["Volume of the box", s.r === 3 ? Math.abs(s.vol).toFixed(3) : "0", s.r === 3 ? "moves" : "still"], ["What the arrow can reach", ["only the centre", "one line", "one flat sheet", "all of space"][s.r]]],
  say: (s) => s.r === 3 ? "Apply the rule once, then again, and mix the three arrows freely: the lights show everywhere this arrow can get to. While the box has any volume at all, that is everywhere." : s.r === 2 ? "The box has gone flat. The arrow sits in a room: the rule can move it around on this sheet, but can never lift it off." : s.r === 1 ? (s.rule === "push" ? "The smallest room, a single line. The next push sends the arrow to the centre, and there is no way back out." : "This line is a room of its own. The rule can only lengthen the arrow along it.") : "Only the centre is left, and the centre never moves.",
};
