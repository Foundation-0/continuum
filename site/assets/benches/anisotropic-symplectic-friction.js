// A valley with loss x² + κy². Each step: x ← x − αλx + b(x − previous x), with α = 1/κ
// and its own momentum b along (λ = 1) and across (λ = κ). The pad shows the loss left
// after 25 steps from (1, 1) at rest, for every pair of settings.
import { seeded } from "./_g5.js";
export const critical = (k) => (1 - 1 / Math.sqrt(k)) ** 2;
export const step = (k, bx, by, [x, y, px, py]) => [x - x / k + bx * (x - px), by * (y - py), x, y];
export const loss = (k, [x, y]) => x * x + k * y * y;
export function lossAfter(k, bx, by, n = 25) { let p = [1, 1, 1, 1]; for (let i = 0; i < n; i++) p = step(k, bx, by, p); return loss(k, p); }

const PACE = 0.3, STEPS = 24, TOP = 0.98, N = 110;
const launch = (s) => { const R = seeded(++s.seed); s.balls = Array.from({ length: N }, (_, i) => { const x = 2 * R() - 1, y = (i % 2 ? 1 : -1) * (0.25 + 0.75 * R()); return { q: [x, y, x + 0.5 * (R() - 0.5), y + 0.8 * (R() - 0.5)], old: [x, y], hue: i % 2 ? 0.03 : 0.6 }; }); s.n = 0; s.u = 0; };
const settle = (s) => { const k = s.k, M = 44, c = (s.map ||= document.createElement("canvas")); c.width = c.height = M; const x = c.getContext("2d"), im = x.createImageData(M, M), best = Math.log(lossAfter(k, critical(k), 0));
  for (let j = 0; j < M; j++) for (let i = 0; i < M; i++) { const v = Math.log(lossAfter(k, (TOP * i) / (M - 1), (TOP * (M - 1 - j)) / (M - 1))) - best, o = 4 * (j * M + i); im.data.set([243, 236, 223, Math.max(6, 225 * Math.exp(-0.9 * Math.max(0, v)))], o); }
  x.putImageData(im, 0, 0); };
const put = (bx, by) => (s) => { const B = critical(s.k); s.bx = bx * B; s.by = by * B; launch(s); };
const pad = (g) => g.w > 620 ? { x: g.w * 0.66, y: g.h * 0.2, m: Math.min(g.w * 0.29, g.h * 0.58) } : { x: 34, y: g.h * (g.h < 380 ? 0.54 : 0.585), m: Math.min(g.w * 0.5, g.h * (g.h < 380 ? 0.35 : 0.33)) };
const aim = (s, g) => { const p = pad(g); s.bx = g.clamp((s.pointer.x - p.x) / p.m) * TOP; s.by = g.clamp((p.y + p.m - s.pointer.y) / p.m) * TOP; };

export default {
  live: true, touch: "none",
  controls: [
    { type: "button", label: "One shared setting", act: put(1, 1) }, { type: "button", label: "One for each direction", act: put(1, 0) },
    { id: "k", type: "choice", label: "Wall steepness", value: 64, options: [[16, "Walls 16× steeper"], [64, "64×"], [100, "100×"]], act: (s) => { const on = s.by > 0.02; settle(s); put(1, on ? 1 : 0)(s); } },
  ],
  init(s) { s.seed = 3; s.bx = s.by = critical(s.k); settle(s); launch(s); },
  down(s, g) { const p = pad(g), { x, y } = s.pointer; s.held = x > p.x - 18 && x < p.x + p.m + 18 && y > p.y - 18 && y < p.y + p.m + 18; if (s.held) { aim(s, g); launch(s); } else launch(s); },
  drag(s, g) { if (s.held) aim(s, g); },
  up(s) { if (s.held) launch(s); s.held = false; },
  draw(g, s) {
    const { w, h } = g, wide = w > 620, p = pad(g), k = s.k, wall = 0.42 + 0.16 * Math.log2(k / 16) / 2;
    const at = g.view3(wide ? w * 0.31 : w * 0.5, wide ? h * 0.52 : h * 0.25, wide ? Math.min(w * 0.22, h * 0.4) : Math.min(w * 0.3, h * 0.2), 1.36 + 0.1 * Math.sin(g.t * 0.2), 0.52, 4.6);
    const V = (x, y) => at([x * 1.7, wall * (x * x / k + y * y) - 0.25, y]);
    for (let i = -8; i <= 8; i++) { const pts = []; for (let j = -14; j <= 14; j++) pts.push(V(i / 8, j / 13)); g.line(pts, `rgba(200,190,215,${0.13 + 0.09 * (1 - Math.abs(i) / 8)})`, 1); }
    for (let j = -6; j <= 6; j++) g.line([V(-1, j / 6), V(1, j / 6)], j ? "rgba(200,190,215,.12)" : "rgba(243,236,223,.6)", j ? 1 : 1.5);
    s.u += g.dt / PACE; while (s.u >= 1) { s.u -= 1; if (++s.n > STEPS) launch(s); else for (const b of s.balls) { b.old = b.q; b.q = step(k, s.bx, s.by, b.q); } }
    const e = s.u * s.u * (3 - 2 * s.u);
    for (const b of s.balls) { const mix = (z, i) => g.clamp(g.lerp(b.old[i], b.q[i], z), -1.08, 1.08), [x, y] = V(mix(e, 0), mix(e, 1)), [x0, y0] = V(mix(Math.max(0, e - 0.35), 0), mix(Math.max(0, e - 0.35), 1)); g.line([[x0, y0], [x, y]], g.phase(b.hue, 0.35), 1.2); g.glow(x, y, wide ? 14 : 11, b.hue, 0.95); }
    g.text(`Step ${Math.max(0, s.n)}`, wide ? 22 : 16, wide ? 32 : 26, { size: 15, color: g.ink });
    const { ctx } = g, X = p.x + (s.bx / TOP) * p.m, Y = p.y + p.m - (s.by / TOP) * p.m, gx = p.x + (critical(k) / TOP) * p.m;
    ctx.imageSmoothingEnabled = true; ctx.drawImage(s.map, p.x, p.y, p.m, p.m); g.line([[p.x, p.y], [p.x + p.m, p.y], [p.x + p.m, p.y + p.m], [p.x, p.y + p.m]], g.faint, 1, true);
    g.dash([p.x, p.y + p.m], [p.x + p.m, p.y], g.ink, 1.2); g.ring(gx, p.y + p.m, 7, g.ink, 1.5); g.ring(X, Y, 11, g.ground, 6); g.ring(X, Y, 11, g.ink, 2.5); g.dot(X, Y, 3);
    g.text("Momentum along the valley", p.x, p.y + p.m + 24, { size: 13 }); ctx.save(); ctx.translate(p.x - 10, p.y + p.m); ctx.rotate(-Math.PI / 2); g.text("Momentum across", 0, 0, { size: 13 }); ctx.restore();
    if (wide) { g.text("Drag the ring", p.x, p.y - 30, { size: 15, color: g.ink }); g.text("Brighter means a better finish", p.x, p.y - 11, { size: 13 }); }
    else { const tx = p.x + p.m + 16; ["Drag the ring.", "Brighter means", "a better finish.", "", "Dashed: the two", "momenta equal"].forEach((t, i) => g.text(t, tx, p.y + 14 + i * 18, { size: 13, color: i ? g.dim : g.ink })); }
    s.ratio = lossAfter(k, s.bx, s.by) / lossAfter(k, critical(k), 0);
  },
  read: (s) => [["Sideways swing carried on", `${(100 * s.by).toFixed(0)}%`, s.by < 0.005 ? "still" : "moves"], ["Height left after 25 steps", s.ratio < 1.005 && s.ratio > 0.995 ? "the reference" : `${s.ratio.toFixed(s.ratio < 10 ? 2 : 1)}× the split setting`]],
  say: (s) => { const B = critical(s.k), split = s.by < 0.02, good = Math.abs(s.bx - B) < 0.03;
    return split && good ? "Every ball drops onto the valley floor in a single step, wherever it came from, then rolls home as fast as a steady roll allows. That takes two settings, one per direction."
      : split ? "The bounce between the walls dies in one step. The roll along the floor is still tuned wrongly, so the finish is slow or overshoots."
      : Math.abs(s.bx - s.by) < 0.03 ? "One momentum for both directions sits on the dashed line. The balls keep swinging between the walls, and the bright strip lies below that line." : "Momentum across the valley keeps the balls swinging from wall to wall. Pull the ring down to the bottom edge."; },
};
