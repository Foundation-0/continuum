// The cat map (x, y) → (2x+y, x+y) mod 15 shuffles 225 cells and undoes itself after 20 steps. Seen through 5 × 5 blocks,
// the spread H = Σ -p ln(p/9) of nine marked cells rises both forwards and backwards. Forgetting after each step makes it climb for good.
export const N = 15, step = ([x, y]) => [(2 * x + y) % N, (x + y) % N], undo = ([x, y]) => [(x - y + N) % N, (2 * y - x + 2 * N) % N];
export const block = ([x, y]) => Math.floor(((x + 1) % N) / 3) + 5 * Math.floor(((y + 1) % N) / 3);
export const entropy = (p) => { const b = new Float64Array(25); for (let x = 0; x < N; x++) for (let y = 0; y < N; y++) b[block([x, y])] += p[x * N + y]; return b.reduce((s, v) => s - (v > 1e-15 ? v * Math.log(v / 9) : 0), 0); };
export const start = () => { const p = new Float64Array(N * N); for (const x of [14, 0, 1]) for (const y of [14, 0, 1]) p[x * N + y] = 1 / 9; return p; };
export const push = (p, map = step) => { const q = new Float64Array(N * N); for (let x = 0; x < N; x++) for (let y = 0; y < N; y++) { const [a, b] = map([x, y]); q[a * N + b] = p[x * N + y]; } return q; };
export const forget = (p) => { const b = new Float64Array(25), q = new Float64Array(N * N); for (let x = 0; x < N; x++) for (let y = 0; y < N; y++) b[block([x, y])] += p[x * N + y]; for (let x = 0; x < N; x++) for (let y = 0; y < N; y++) q[x * N + y] = b[block([x, y])] / 9; return q; };
// 41 frames, t = -20 .. 20.
export function story(blur) { const go = (map) => { const out = [start()]; for (let t = 0; t < 20; t++) { const q = push(out[t], map); out.push(blur ? forget(q) : q); } return out; }; return [...go(undo).slice(1).reverse(), ...go(step)].map((p) => ({ p, H: entropy(p) })); }
export default {
  live: true,
  controls: [
    { type: "button", label: "Play forwards", act: (s) => { s.dir = 1; if (s.t >= 20) s.t = 0; } }, { type: "button", label: "Play backwards", act: (s) => { s.dir = -1; if (s.t <= -20) s.t = 0; } }, { type: "button", label: "Pause", act: (s) => { s.dir = 0; } },
    { id: "blur", type: "toggle", label: "Forget after every step", value: false },
  ],
  init(s) { s.t = 2.6; s.dir = 1; s.tales = [story(false), story(true)]; s.home = Array.from({ length: N * N }, (_, i) => [Math.floor(i / N), i % N]); s.paths = [s.home]; for (let t = 1; t <= 20; t++) s.paths.push(s.paths[t - 1].map(step)); },
  scrub(s) { const f = s.f; if (f && s.pointer.y > f.y - 20 && s.pointer.x > f.x - 20) { s.dir = 0; s.t = Math.max(-20, Math.min(20, f.invX(s.pointer.x))); } }, drag(s) { this.scrub(s); }, down(s) { this.scrub(s); },
  draw(g, s) {
    const { w, h } = g, side = w > 560, S = side ? Math.min(w * 0.52, h - 40) : Math.min(w - 30, h * 0.62), x0 = side ? w * 0.03 : (w - S) / 2, y0 = side ? (h - S) / 2 : 12, c = S / N, tale = s.tales[+s.blur];
    s.t += s.dir * g.dt * 0.95; if (Math.abs(s.t) >= 20) { s.t = Math.sign(s.t) * 20; s.dir = 0; } const near = Math.round(s.t), a = Math.floor(s.t), raw = s.t - a, u = g.clamp((raw - 0.35) / 0.65), now = tale[(s.now = raw > 0.98 ? a + 1 : a) + 20]; s.H = now.H;
    const back = (t) => ((t % 20) + 20) % 20, from = s.paths[back(a)], place = ([x, y], k) => { const q = k * k * (3 - 2 * k) * 2, y1 = y + x * Math.min(1, q), x1 = x + y1 * Math.max(0, q - 1); return [(x1 + 7) % N, (y1 + 7) % N]; };
    const b = new Float64Array(25); now.p.forEach((v, i) => { b[block([Math.floor(i / N), i % N])] += v; });
    for (let i = 0; i < 25; i++) { const bx = x0 + ((i % 5) * 3) * c, by = y0 + Math.floor(i / 5) * 3 * c, v = Math.sqrt(b[(i % 5 + 3) % 5 + 5 * ((Math.floor(i / 5) + 3) % 5)]); g.fill([[bx + 1.5, by + 1.5], [bx + 3 * c - 1.5, by + 1.5], [bx + 3 * c - 1.5, by + 3 * c - 1.5], [bx + 1.5, by + 3 * c - 1.5]], `rgba(243,236,223,${s.blur ? 0.03 : 0.05 + 0.5 * v})`); }
    const marks = []; g.ctx.save(); g.ctx.beginPath(); g.ctx.rect(x0, y0, S, S); g.ctx.clip();
    for (let i = 0; i < N * N; i++) { const [hx, hy] = s.home[i], dx = ((hx + 7) % N) - 7, dy = ((hy + 7) % N) - 7, mark = Math.abs(dx) < 2 && Math.abs(dy) < 2, [X, Y] = s.blur ? [(s.home[i][0] + 7) % N, (s.home[i][1] + 7) % N] : place(from[i], u), px = x0 + (X + 0.5) * c, py = y0 + (Y + 0.5) * c, hue = Math.atan2(dy, dx) / 6.2832, far = Math.hypot(dx, dy) / 9.9;
      const tile = (r, col) => { g.ctx.fillStyle = col; for (const X of [px, px - S]) for (const Y of [py, py - S]) if (X > x0 - c && Y > y0 - c) g.ctx.fillRect(X - r, Y - r, 2 * r, 2 * r); };
      if (s.blur) { tile(c * 0.44, `rgba(243,236,223,${0.03 + 2.5 * Math.sqrt(now.p[i])})`); continue; } tile(c * 0.45, g.phase(hue, mark ? 0.95 : 0.2 + 0.42 * far)); if (mark) marks.push([px, py, hue]); }
    for (let i = 0; i <= 5; i++) { g.line([[x0 + i * S / 5, y0], [x0 + i * S / 5, y0 + S]], "rgba(243,236,223,.4)", 1); g.line([[x0, y0 + i * S / 5], [x0 + S, y0 + i * S / 5]], "rgba(243,236,223,.4)", 1); }
    for (const [px, py, hue] of marks) { g.glow(px, py, c * 1.5, hue, 0.8); g.ring(px, py, c * 0.3, g.ink, 2.4); } g.ctx.restore();
    const f = (s.f = side ? g.frame(w * 0.61, h * 0.25, w * 0.35, h * 0.46, [-20, 20], [2, 5.6]) : g.frame(18, y0 + S + 40, w - 36, h - y0 - S - 78, [-20, 20], [2, 5.6]));
    g.text("How spread out it looks", f.x, f.y - 14, { size: 14, color: g.ink }); g.line([[f.x, f.y + f.h], [f.x + f.w, f.y + f.h]], g.faint, 1); g.dash([f.X(0), f.y], [f.X(0), f.y + f.h], g.faint); g.dash([f.x, f.Y(Math.log(9))], [f.x + f.w, f.Y(Math.log(9))], g.faint);
    const curve = (T) => T.map((q, i) => [f.X(i - 20), f.Y(q.H)]); g.line(curve(s.tales[+!s.blur]), "rgba(200,190,215,.22)", 1.2); g.line(curve(tale), g.ink, 2.2); const X = f.X(s.t), i = Math.min(39, a + 20), Y = f.Y(g.lerp(tale[i].H, tale[i + 1].H, raw)); g.glow(X, Y, 22, 0.02, 1); g.dot(X, Y, 4.5);
    for (const [v, t, al] of [[-20, "20 back", "left"], [0, "start", "center"], [20, "20 on", "right"]]) g.text(t, f.X(v), f.y + f.h + 18, { size: 13, align: al });
  },
  read: (s) => [["Step", String(s.now)], ["Spread seen through the squares", s.H.toFixed(3)], ["Hidden by the squares", (s.H - (s.blur ? s.H : Math.log(9))).toFixed(3), s.H > 2.2 && !s.blur ? "moves" : "still"]],
  say: (s) => s.blur ? "Now the fine detail is thrown away after every step, in either direction. The spread only climbs. The forgetting makes the arrow, not the shuffle." : s.now % 20 === 0 ? (s.now ? "After twenty shuffles every tile is home and the lost order is back. Nothing was ever destroyed, only hidden." : "Nine marked tiles sit together. Play the shuffle either way and watch the curve.") : `${Math.abs(s.now)} shuffle${Math.abs(s.now) > 1 ? "s" : ""} ${s.now < 0 ? "backwards" : "forwards"}: through the big squares the nine marked tiles look scattered. The curve is the same in both directions, so it cannot tell past from future.`,
};
