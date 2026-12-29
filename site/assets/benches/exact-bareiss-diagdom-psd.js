// Q(x,y) = ax² + 2bxy + cy² and its exact rewrite a·Q = (ax+by)² + (ac-b²)y². The leftover ac-b² decides bowl or
// saddle; the glance test |b| ≤ a, |b| ≤ c only certifies some of the bowls. A marble rolls on the real surface.
import { glide, sheet } from "./_g2.js";
export const Q = ({ a, b, c }, x, y) => a * x * x + 2 * b * x * y + c * y * y;
export const leftover = ({ a, b, c }) => a * c - b * b;
export const squares = ({ a, b, c }, x, y) => [(a * x + b * y) ** 2, (a * c - b * b) * y * y];
export const zone = ({ a, b, c }) => (leftover({ a, b, c }) < 0 ? "saddle" : Math.abs(b) <= a && Math.abs(b) <= c ? "glance" : "exact");
const HUE = { glance: 0.02, exact: 0.5, saddle: 0.25 }, B = 6, TOP = 9, put = (a, b, c) => (s) => { s.set("a", a); s.set("b", b); s.set("c", c); drop(s); };
function drop(s) { const bad = leftover(s) < 0, n = Math.hypot(s.b, s.a), k = bad ? 0.14 : 1; s.ball = bad ? [(-s.b / n) * k, (s.a / n) * k] : [0.85, -0.75]; s.vel = [0, 0]; s.age = 0; s.path = []; }
const place = (s, g) => { const f = s.map; s.set("b", g.clamp(Math.round(f.invX(s.pointer.x) * 4) / 4, -B, B)); s.set("c", g.clamp(Math.round(f.invY(s.pointer.y) * 4) / 4, 0, TOP)); };
const R = (id, min, max, value) => ({ id, label: id, min, max, step: 0.25, value, act: drop });

export default {
  live: true, touch: "none",
  controls: [{ type: "button", label: "Clear bowl (4, 2, 5)", act: put(4, 2, 5) }, { type: "button", label: "Just a saddle (2, 3, 4)", act: put(2, 3, 4) }, R("a", 1, 6, 2), R("b", -B, B, 3), R("c", 0, TOP, 4)],
  init(s) { drop(s); s.m = { a: s.a, b: s.b, c: s.c }; },
  down(s, g) { const f = s.map; s.hold = f && s.pointer.x > f.x - 14 && s.pointer.x < f.x + f.w + 14 && s.pointer.y > f.y - 14 && s.pointer.y < f.y + f.h + 14; if (s.hold) place(s, g); }, drag(s, g) { if (s.hold) place(s, g); }, up(s) { drop(s); },
  draw(g, s) {
    const { w, h } = g, wide = w > 560, m = s.m; for (const k of ["a", "b", "c"]) m[k] = glide(m[k], s[k], g.dt, 7);
    const big = Math.max(3, Math.abs(Q(m, 1, 1)), Math.abs(Q(m, 1, -1))), sc = 0.95 / big, Z = (x, y) => Q(m, x, y) * sc, V = g.view3(wide ? w * 0.29 : w / 2, h * (wide ? 0.56 : 0.3), wide ? Math.min(w * 0.19, h * 0.3) : Math.min(w * 0.29, h * 0.19), 0.6 + 0.3 * Math.sin(g.t * 0.2), 0.5);
    sheet(g, V, Z, 16, 0.6); const bad = leftover(s) < 0, dn = Math.hypot(s.b, s.a), dir = [-s.b / dn, s.a / dn];
    if (bad) { const reach = 1 / Math.max(Math.abs(dir[0]), Math.abs(dir[1])), run = Array.from({ length: 25 }, (_, i) => { const t = (i / 24) * reach, [x, y] = dir.map((q) => q * t); return V([x, Z(x, y), y]).slice(0, 2); }); g.line(run, g.ink, 2.4); g.arrow(...run[22], ...run[24], g.ink, 2.4, 13); g.arrow(...run[19], ...run[24], g.ink, 2.4, 13); }
    // marble: gravity along the slope, with a little friction
    const mean = (m.a + m.c) / 2, low = mean - Math.hypot((m.a - m.c) / 2, m.b), F = low < 0 ? Math.min(12, 1.8 / -low) : 9 / (m.a + m.c + 2 * Math.abs(m.b)); s.age += g.dt; let [x, y] = s.ball; const off = Math.max(Math.abs(x), Math.abs(y)) > 1.02;
    if (!off) for (let i = 0; i < 6; i++) { const dt = g.dt / 6; s.vel[0] += -(m.a * x + m.b * y) * F * dt; s.vel[1] += -(m.b * x + m.c * y) * F * dt; s.vel = s.vel.map((v) => v * Math.exp(-0.75 * dt)); x += s.vel[0] * dt; y += s.vel[1] * dt; } else { s.fall = (s.fall || 0) + g.dt; x += s.vel[0] * g.dt; y += s.vel[1] * g.dt; }
    s.ball = [x, y]; const p = V([x, Q(m, x, y) * sc + 0.05 - (off ? 2.5 * s.fall ** 2 : 0), y]); s.path.push([p[0], p[1]]); if (s.path.length > 36) s.path.shift(); if (s.path.length > 1) g.line(s.path, "rgba(243,236,223,.35)", 1.5); const seen = off ? Math.max(0, 1 - s.fall) : 1; g.glow(p[0], p[1], 26, 0.75, seen); g.dot(p[0], p[1], 7 * seen, g.ink); if ((off && s.fall > 1) || s.age > 6) { s.fall = 0; drop(s); }
    // the map of all (b, c) for this a
    const f = (s.map = wide ? g.frame(w * 0.62, 34, w * 0.35, h * 0.5, [-B, B], [0, TOP]) : g.frame(26, h * 0.59, w * 0.56, h * 0.33, [-B, B], [0, TOP])), par = Array.from({ length: 97 }, (_, i) => { const b = -B + i / 8; return [f.X(b), f.Y(Math.min(TOP, (b * b) / s.a))]; });
    g.fill([[f.x, f.y + f.h], [f.x, f.y], [f.x + f.w, f.y], [f.x + f.w, f.y + f.h]], g.phase(0.25, 0.16)); const r = Math.sqrt(s.a * TOP), inside = [[f.X(-Math.min(B, r)), f.y], ...par.filter((q) => q[1] > f.y + 0.01), [f.X(Math.min(B, r)), f.y]]; g.fill(inside, g.ground); g.fill(inside, g.phase(0.5, 0.42));
    const q = Math.min(s.a, B), wedge = [[f.X(0), f.Y(0)], [f.X(q), f.Y(Math.min(TOP, q))], [f.X(q), f.y], [f.X(-q), f.y], [f.X(-q), f.Y(Math.min(TOP, q))]]; g.fill(wedge, g.ground); g.fill(wedge, g.phase(0.02, 0.45)); g.line(wedge, g.phase(0.02), 1.3, true); g.line(par.filter((v) => v[1] > f.y + 0.01), g.ink, 2);
    const X = f.X(s.b), Y = f.Y(s.c), hue = HUE[zone(s)]; g.glow(X, Y, 26, hue, 1); g.dot(X, Y, 6, g.ink); g.text("b", f.x + f.w, f.y + f.h + 17, { align: "right" }); g.text("c", f.x - 7, f.y + 12, { align: "right" }); g.text("saddle", f.x + f.w - 8, f.y + f.h - 9, { align: "right", color: g.ink }); g.text(wide ? "bowl at a glance" : "at a glance", f.X(0), f.y + 20, { align: "center", color: g.ink });
    // the rewrite a·Q = square + leftover·y², in proportion, along the line from the centre through the marble
    const far = Math.max(Math.abs(x), Math.abs(y), 1e-6), S = squares(m, x / far, y / far), size = wide ? Math.min(w * 0.12, h * 0.17) : Math.min(w * 0.19, h * 0.115), most = Math.max(...S.map(Math.abs), 1e-9), base = wide ? h - 32 : h * 0.73, cx = wide ? [w * 0.7, w * 0.89] : [w * 0.82, w * 0.82];
    g.text(wide ? "height under the marble × a =" : "height × a =", wide ? w * 0.795 : cx[0], base - size - 14, { size: 13, align: "center" });
    S.forEach((v, i) => { const e = Math.sqrt(Math.abs(v) / most) * size, by = wide ? base : base + i * h * 0.205, box = [[cx[i] - e / 2, by - e], [cx[i] + e / 2, by - e], [cx[i] + e / 2, by], [cx[i] - e / 2, by]], tint = v < 0 ? 0.25 : i ? 0.5 : 0.02;
      if (v >= 0) g.fill(box, g.phase(tint, 0.5)); else { g.line([box[0], box[2]], g.phase(tint, 0.6), 1); g.line([box[1], box[3]], g.phase(tint, 0.6), 1); } g.line(box, g.phase(tint), 1.8, true); g.line([[cx[i] - size / 2, by], [cx[i] + size / 2, by]], g.dim, 1); g.text(i ? (v < 0 ? "minus this" : "plus this") : "a square", cx[i], by + 18, { size: 13, align: "center" }); });
  },
  read: (s) => { const L = leftover(s), z = zone(s); return [["Leftover ac − b²", String(+L.toFixed(4)).replace("-", "−"), L < 0 ? "moves" : "still"], ["Glance test", z === "glance" ? "bowl" : "cannot say"], ["Exact test", L < 0 ? "saddle" : L ? "bowl" : "flat valley"]]; },
  say: (s) => { const z = zone(s), L = leftover(s); return z === "saddle" ? "The leftover is negative, so there is a way down. The arrow points along (−b, a), and the marble finds it." : z === "exact" ? "The quick glance cannot decide here, yet the leftover is not negative. It is a bowl after all, in every direction." : L ? "A bowl, and you can tell at a glance, because the diagonal numbers are at least as big as b. Drag the dot across the map." : "Right on the boundary. The surface never dips, but it has one perfectly flat direction."; },
};
