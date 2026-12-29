// Three rooms in a ring. The counts settle; whether anything still flows round
// depends on one comparison: a·b·c against d·e·f.
export function stationary({ a, b, c, d, e, f }) {
  const A = [b * c + d * e + d * c, c * a + e * f + e * a, a * b + f * d + f * b], Z = A[0] + A[1] + A[2];
  return { pi: A.map((x) => x / Z), J: (a * b * c - d * e * f) / Z, Z };
}
const COUNT = 420, R = (id, label, value) => ({ id, label, min: 0, max: 4, step: 0.5, value, fmt: (v) => v.toFixed(1) });
const preset = (v) => (s) => ["a", "b", "c", "d", "e", "f"].forEach((k, i) => s.set(k, v[i]));

export default {
  live: true,
  controls: [
    { type: "button", label: "Still and flowing", act: preset([3, 2, 2, 1, 1, 1]) },
    { type: "button", label: "Still and balanced", act: preset([2, 3, 1, 3, 1, 2]) },
    R("a", "Forward 1 → 2", 3), R("b", "Forward 2 → 3", 2), R("c", "Forward 3 → 1", 2),
    R("d", "Back 2 → 1", 1), R("e", "Back 3 → 2", 1), R("f", "Back 1 → 3", 1),
  ],
  init(s) { s.p = Array.from({ length: COUNT }, (_, i) => { const r = 0.62 * Math.sqrt(Math.random()), q = 7 * Math.random(); return { room: i % 3, to: -1, u: 0, x: r * Math.cos(q), y: r * Math.sin(q) }; }); s.net = 0; s.clock = 0; },
  draw(g, s) {
    const { w, h } = g, cx = w / 2, cy = h * 0.54, rad = Math.min(w * 0.36, h * 0.36), size = rad * 0.46;
    const room = [0, 1, 2].map((i) => { const a = -Math.PI / 2 + (i * 2 * Math.PI) / 3; return [cx + rad * Math.cos(a), cy + rad * Math.sin(a)]; });
    const out = [[[1, s.a], [2, s.f]], [[2, s.b], [0, s.d]], [[0, s.c], [1, s.e]]], count = [0, 0, 0], speed = 0.35;
    for (const [i, [x, y]] of room.entries()) { g.ring(x, y, size, g.faint, 1); g.line([room[i], room[(i + 1) % 3]], g.faint, 1); }
    for (const p of s.p) {
      if (p.to < 0) { // waiting in a room: leave at the stated rates
        for (const [j, k] of out[p.room]) if (Math.random() < k * speed * g.dt) { p.to = j; p.u = 0; s.net += j === (p.room + 1) % 3 ? 1 : -1; break; }
      } else if ((p.u += g.dt * 2.2) >= 1) { p.room = p.to; p.to = -1; }
      const [x0, y0] = room[p.room], ox = p.x * size * 1.25, oy = p.y * size * 1.25; count[p.room]++;
      if (p.to < 0) g.glow(x0 + ox, y0 + oy, 6, p.room / 3, 0.7);
      else { const [x1, y1] = room[p.to], fwd = p.to === (p.room + 1) % 3, u = p.u, b = (fwd ? 1 : -1) * Math.sin(u * Math.PI) * 14;
        const nx = -(y1 - y0) / rad, ny = (x1 - x0) / rad; g.glow(g.lerp(x0, x1, u) + ox * 0.5 - nx * b, g.lerp(y0, y1, u) + oy * 0.5 - ny * b, 9, fwd ? 0.12 : 0.55, 1); }
    }
    s.clock += g.dt; s.q = stationary(s);
    room.forEach(([x, y], i) => { g.text(String(i + 1), x, y - size - 10, { size: 17, color: g.ink, align: "center" }); g.text(`${((100 * count[i]) / COUNT).toFixed(0)}% now, ${(100 * s.q.pi[i]).toFixed(0)}% expected`, x, y + size + 20, { size: 13, align: "center" }); });
  },
  read: (s) => [["Forward product a·b·c", (s.a * s.b * s.c).toFixed(2)], ["Back product d·e·f", (s.d * s.e * s.f).toFixed(2)], ["Current round the ring", Number.isFinite(s.q.J) ? s.q.J.toFixed(4) : "none", Math.abs(s.q.J) < 1e-9 ? "still" : "moves"]],
  say: (s) => !Number.isFinite(s.q.J) ? "With these rates some rooms never exchange anyone." : Math.abs(s.q.J) < 1e-9 ? "The crowd in each room is steady, and nothing circulates. The two products are equal." : `The crowd in each room is steady, yet people keep going round ${s.q.J > 0 ? "forward" : "backward"}. Counting heads would never tell you.`,
};
