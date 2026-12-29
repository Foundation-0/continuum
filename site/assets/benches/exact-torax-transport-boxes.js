// Three cells of heat, stepped in time. The landscape is how far the fastest pattern overshoots in one step
// (minus the most negative multiplier), over two dials. Above 1 every swing is bigger than the last.
import { still } from "./_g4.js";
const TH = 3 / 16, NE = 3 / 16, NI = 5 / 16, GA = 3 / 32, BETA = 9 / 8; export const SPIKE = [1 / 4, 3 / 4, 512], SAFE = 64 / 231;
export const conduct = (r2, w = SPIKE[2]) => BETA / (1 + w * w * r2);
export function multipliers(b, h) { const out = []; for (const k of [0, 1, 3]) { const u = 1 / 8 + k * (NE + b) + GA, v = 1 / 8 + k * (NI + b) + 2 * GA, q = Math.sqrt((u - v) ** 2 + 8 * GA * GA); for (const l of [(u + v + q) / 2, (u + v - q) / 2]) out.push(1 - (h * l) / (1 + TH * h * l)); } return out; }
export const lowest = (r2, h) => Math.min(...multipliers(conduct(r2), h));
export const size = (r2, h) => Math.max(...multipliers(conduct(r2), h).map(Math.abs));
const near = (n) => { const g = (v) => Math.round(v * (n - 1)) / (n - 1); return [g(SPIKE[0]), g(SPIKE[1])]; }, NEAR = near(64), R2 = (NEAR[0] - SPIKE[0]) ** 2 + (NEAR[1] - SPIKE[1]) ** 2;
export const sampled = (h, n = 64) => { let m = 0; for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) m = Math.max(m, size((i / (n - 1) - SPIKE[0]) ** 2 + (j / (n - 1) - SPIKE[1]) ** 2, h)); return m; };
const rewind = (s) => { if (s.forH !== s.h) s.worst = sampled((s.forH = s.h)); s.n = 0; s.u = 0; s.trace = [1]; if (still()) { const f = lowest(s.at === "spike" ? 0 : R2, s.h); s.n = 14; for (let i = 1; i < 15; i++) s.trace.push(f ** i); } };

export default {
  live: true,
  controls: [
    { type: "choice", id: "at", label: "Where the dials sit", value: "spike", options: [["spike", "Dials on the spike"], ["sample", "Dials on nearest sample"]], act: rewind },
    { id: "zoom", label: "Zoom on the dials", min: 0, max: 8.5, step: 0.01, value: 5.3, fmt: (v) => `${Math.round(2 ** v)}×` },
    { id: "h", label: "Length of a time step", min: 0.1, max: 0.9, step: 0.005, value: 0.75, fmt: (v) => v.toFixed(3), act: rewind },
    { type: "button", label: "Certified safe step", act: (s) => { s.set("h", SAFE); rewind(s); } },
  ],
  init(s) { s.yaw = 0.62; rewind(s); },
  drag(s, g, dx) { s.yaw += dx * 0.008; },
  draw(g, s) {
    const { w, h } = g, split = Math.round(h * 0.66), sc = Math.min(w * 0.33, split * 0.41), P = g.view3(w / 2, split * 0.68, sc, s.yaw, 0.42, 7), M = 40, half = 0.5 / 2 ** s.zoom, up = (v) => 0.95 * v;
    const cell = (i) => (2 * i) / M - 1, V = []; for (let i = 0; i <= M; i++) { V[i] = []; for (let j = 0; j <= M; j++) V[i][j] = -lowest((cell(i) * half) ** 2 + (cell(j) * half) ** 2, s.h); }
    const top = -lowest(0, s.h), lines = [];
    for (let i = 0; i <= M; i++) for (const flip of [0, 1]) { const pts = []; for (let j = 0; j <= M; j++) { const a = flip ? [cell(j), cell(i), V[j][i]] : [cell(i), cell(j), V[i][j]]; pts.push([...P([a[0], up(a[2]), a[1]]), a[2]]); } lines.push(pts); }
    const batch = Array.from({ length: 11 }, () => new Path2D()); // segments grouped by brightness
    for (const p of lines) for (let k = 1; k < p.length; k++) { const a = p[k - 1], b = p[k], v = Math.max(a[3], b[3]), q = batch[v > 1 ? 10 : Math.round(9 * g.clamp(0.18 + 0.7 * g.clamp(v) + 0.12 * a[2]))]; q.moveTo(a[0], a[1]); q.lineTo(b[0], b[1]); }
    batch.forEach((q, k) => { g.ctx.strokeStyle = k === 10 ? g.phase(0, 0.95) : `rgba(200,190,215,${0.07 + 0.065 * k})`; g.ctx.lineWidth = k === 10 ? 1.8 : 1; g.ctx.stroke(q); });
    const lid = [[-1, -1], [1, -1], [1, 1], [-1, 1]].map(([x, z]) => P([x, up(1), z])); g.fill(lid, "rgba(243,236,223,.055)"); g.line(lid, "rgba(243,236,223,.6)", 1, true);
    if (top > 1) { const [x, y] = P([0, up(top), 0]); g.glow(x, y, 46, 0, 0.55 + 0.35 * Math.abs(Math.cos(Math.PI * s.u))); }
    for (let i = 0; i < 64; i++) for (let j = 0; j < 64; j++) { const dx = (i / 63 - SPIKE[0]) / half, dz = (j / 63 - SPIKE[1]) / half; if (Math.abs(dx) > 1 || Math.abs(dz) > 1) continue; const [x, y] = P([dx, up(-lowest((dx * half) ** 2 + (dz * half) ** 2, s.h)), dz]); if (s.zoom > 3) g.glow(x, y, 14, 0.75, 0.9); g.dot(x, y, s.zoom > 3 ? 2.6 : 1.1, g.phase(0.75)); }
    g.text("Above this ceiling, every step swings wider", w / 2, 22, { align: "center", color: g.ink, size: w < 420 ? 14 : 15 });
    // three cells, stepping
    const r2 = s.at === "spike" ? 0 : R2, f = lowest(r2, s.h), hue = Math.abs(f) > 1 ? 0 : 0.75; s.f = f; s.top = top;
    if (!still()) s.u += g.dt * 1.7; if (s.u >= 1) { s.u -= 1; s.n++; s.trace.push(f ** s.n); if (s.n > 17) rewind(s); }
    const e = g.clamp(s.u * 1.6), now = g.lerp(f ** s.n, f ** (s.n + 1), e * e * (3 - 2 * e)), base = split + (h - split) * 0.52, amp = (h - split) * 0.075, bw = Math.min(34, w * 0.07), x0 = 22;
    g.line([[0, split + 6], [w, split + 6]], g.faint, 1); g.line([[14, base], [14 + 3 * bw * 1.35 + 14, base]], g.dim, 1);
    [0.5, -1, 0.5].forEach((m, i) => { const v = -m * now, H = g.clamp(v * amp * 1.1, -(h - split) * 0.42, (h - split) * 0.36), x = x0 + i * bw * 1.35; g.ctx.fillStyle = v > 0 ? g.phase(0, 0.9) : g.phase(0.5, 0.9); g.ctx.fillRect(x, Math.min(base, base - H), bw, Math.abs(H)); });
    const tx = x0 + 3 * bw * 1.35 + 24, dxs = (w - tx - 14) / 18, Y = (v) => base - g.clamp(v * amp, -(h - split) * 0.42, (h - split) * 0.36); g.line([[tx, base], [w - 14, base]], g.faint, 1);
    g.line([...s.trace.map((v, i) => [tx + i * dxs, Y(v)]), [tx + (s.n + e) * dxs, Y(now)]], g.phase(hue), 2); g.dot(tx + (s.n + e) * dxs, Y(now), 4, g.ink);
    g.text("Three cells", x0 - 8, h - 8, { size: 13 }); g.text("Middle cell, step by step", w - 14, h - 8, { size: 13, align: "right" });
  },
  read: (s) => [["Multiplier at the dials", s.f.toFixed(4).replace("-", "\u2212"), Math.abs(s.f) > 1 ? "wrong" : "still"], ["Peak of the spike", s.top > 0 ? s.top.toFixed(4) : "no overshoot", s.top > 1 ? "wrong" : "still"], ["Largest of 4,096 samples", s.worst.toFixed(4), s.worst > 1 ? "wrong" : "still"]],
  say: (s) => s.top <= 1 ? s.h < SAFE + 1e-9 ? "With this step the spike never reaches the ceiling. Exact box checks certify the whole square as safe at a step of 64/231." : "At this step length the spike stays below the ceiling, so swings fade everywhere in this picture."
    : s.at === "spike" ? s.zoom < 4 ? "From here the spike is thinner than the drawing can show, and the sampled dots all pass. The cells below still swing wider every step. Zoom in." : "On the spike the middle cell overshoots past even and keeps going: hot, cold, hotter, colder. The needle fits between the sampled dots, so a grid check misses it." : "At the nearest sampled dot, the cells calm down and all looks well. The spike is a hair's breadth away.",
};
