// Clocks stepping round a ring. Forward share p. The price tag compares spread × waste with 2 × drift²:
// continuous time gives ln(p/(1−p)) / (2(2p−1)) ≥ 1; ticking time gives 4p(1−p)·ln(p/(1−p)) / (2(2p−1)).
export const priceFlow = (p) => { const m = 2 * p - 1; return Math.abs(m) < 1e-6 ? 1 : Math.log(p / (1 - p)) / (2 * m); };
export const priceTick = (p) => 4 * p * (1 - p) * priceFlow(p);
export const ticking = (p) => { const m = 2 * p - 1, spread = 4 * p * (1 - p), waste = m * Math.log(p / (1 - p)); return { product: spread * waste, floor: 2 * m * m }; };

const N = 260, SITES = 24, RATE = 5;
const start = (s) => { s.age = 0; s.tick = 0; s.c = Array.from({ length: N }, () => ({ n: 0, from: 0, u: 1, r: Math.random() })); };
const graph = (g) => (g.w > 620 ? g.frame(g.w * 0.6, g.h * 0.2, g.w * 0.36, g.h * 0.58, [0.5, 0.98], [0, 2.2]) : g.frame(30, g.h * 0.63, g.w - 46, g.h * 0.28, [0.5, 0.98], [0, 2.2]));
const pick = (s, g) => { const f = graph(g), { x, y } = s.pointer; if (x > f.x - 12 && y > f.y - 20 && y < f.y + f.h + 20) s.set("p", g.clamp(Math.round(f.invX(x) * 100) / 100, 0.52, 0.98)); };
export default {
  live: true, touch: "none",
  controls: [
    { id: "mode", type: "choice", label: "How time passes", value: "tick", options: [["flow", "Time flows"], ["tick", "Time ticks"]], act: start },
    { id: "p", label: "Share of steps that go forward", min: 0.52, max: 0.98, step: 0.01, value: 0.9, fmt: (v) => `${Math.round(100 * v)}%` },
    { type: "button", label: "Line the hands up", act: start },
  ],
  init(s) { start(s); for (let k = 0; k < 9; k++) for (const c of s.c) { c.n += Math.random() < s.p ? 1 : -1; c.from = c.n; } },
  down: pick, drag: pick,
  draw(g, s) {
    const { w, h } = g, wide = w > 620, cx = wide ? w * 0.29 : w / 2, cy = wide ? h * 0.5 : h * 0.27, R = wide ? Math.min(w * 0.25, h * 0.42) : Math.min(w * 0.4, h * 0.23), dt = g.dt, ang = (n) => (n / SITES) * 2 * Math.PI - Math.PI / 2;
    s.age += dt; if (s.age > 14) start(s);
    s.tick += dt * 2.4; const beat = s.tick >= 1; if (beat) s.tick -= 1;
    for (const c of s.c) { c.u = Math.min(1, c.u + dt * 7); const go = s.mode === "tick" ? beat : Math.random() < 2.4 * dt; if (go) { c.from = c.n; c.n += Math.random() < s.p ? 1 : -1; c.u = 0; } }
    g.ring(cx, cy, R * 1.05, g.faint, 1); for (let i = 0; i < SITES; i++) { const a = ang(i); g.line([[cx + R * 0.98 * Math.cos(a), cy + R * 0.98 * Math.sin(a)], [cx + R * 1.05 * Math.cos(a), cy + R * 1.05 * Math.sin(a)]], "rgba(243,236,223,.4)", 1.2); }
    let sx = 0, sy = 0; const seen = new Map();
    for (const c of s.c) { const e = 1 - (1 - c.u) ** 3, n = c.from + (c.n - c.from) * e, a = ang(n), r = R * (0.5 + 0.44 * c.r); sx += Math.cos(a); sy += Math.sin(a); const k = ((c.n % SITES) + SITES) % SITES; seen.set(k, (seen.get(k) || 0) + 1); g.glow(cx + r * Math.cos(a), cy + r * Math.sin(a), 8, n / SITES, 0.72); }
    for (const [k, v] of seen) { const a = ang(k), L = R * 0.46; g.line([[cx, cy], [cx + L * Math.cos(a), cy + L * Math.sin(a)]], g.phase(k / SITES, Math.min(0.95, 0.12 + v / 60)), 1 + (v / N) * 16); }
    s.agree = Math.hypot(sx, sy) / N; g.dot(cx, cy, 5); const pulse = s.mode === "tick" ? 1 - s.tick : 0; if (pulse) g.ring(cx, cy, R * 1.05 + 5, `rgba(243,236,223,${0.5 * pulse ** 3})`, 3);
    // The price tag, with its supposed floor at 1.
    const f = graph(g), fn = s.mode === "tick" ? priceTick : priceFlow, other = s.mode === "tick" ? priceFlow : priceTick, y1 = f.Y(1), v = (s.price = fn(s.p));
    g.fill([[f.x, y1], [f.x + f.w, y1], [f.x + f.w, f.y + f.h], [f.x, f.y + f.h]], g.phase(0.25, 0.09)); g.line([[f.x, y1], [f.x + f.w, y1]], g.ink, 2);
    g.plot(f, other, 0.501, 0.98, "rgba(200,190,215,.3)", 1.4); g.plot(f, fn, 0.501, 0.98, v < 1 ? g.phase(0.25) : g.phase(0.75), 3); g.line([[f.x, f.y], [f.x, f.y + f.h], [f.x + f.w, f.y + f.h]], g.faint, 1);
    const X = f.X(s.p), Yv = f.Y(v); g.line([[X, y1], [X, Yv]], v < 1 ? g.phase(0.25) : g.phase(0.75), 2); g.glow(X, Yv, 30, v < 1 ? 0.25 : 0.75, 1); g.dot(X, Yv, 5);
    g.text("Price paid ÷ price the formula demands", f.x - (wide ? 0 : 14), f.y - 14, { size: wide && w < 720 ? 13 : 14, color: g.ink }); g.text("supposed floor", f.x + 8, Math.min(y1 + 40, f.y + f.h - 7), { size: 13 }); g.text("1", f.x - 8, y1 + 5, { size: 13, align: "right" }); g.text("0", f.x - 8, f.y + f.h + 4, { size: 13, align: "right" }); g.text("steadier direction →", f.x + f.w, f.y + f.h + 19, { size: 13, align: "right" });
  },
  read: (s) => { const t = ticking(s.p); return [["Price paid ÷ price demanded", s.price.toFixed(3), s.price < 1 - 1e-9 ? "wrong" : "still"], ...(s.mode === "tick" ? [["Spread × waste", t.product.toFixed(3)], ["Formula says at least", t.floor.toFixed(3)]] : [["How well the hands agree", `${(100 * s.agree).toFixed(0)}%`]])]; },
  say: (s) => s.mode === "flow" ? "Each hand jumps at its own random moments. A steadier crowd of clocks always costs waste heat, and the price never drops below the floor." : Math.abs(s.p - 0.9) < 0.001 ? "Now every hand moves on the same beat. With nine steps in ten going forward, the clocks pay about half of what the formula says they must. The floor is broken." : `Now every hand moves on the same beat, and at this setting the clocks pay ${s.price.toFixed(2)} of what the formula demands.`,
};
