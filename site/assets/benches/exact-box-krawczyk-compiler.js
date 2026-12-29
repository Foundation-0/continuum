// Two dials, two hidden discs of radius d = 1/1024. The natural frequencies are ±√(r²−d²): real outside, imaginary
// inside. A grid tests points; the box test bounds 4(r²−d²) over a whole box and splits any box it cannot settle.
import { glide, still } from "./_g4.js";
export const DISCS = [[43 / 128, 73 / 128], [91 / 128, 21 / 128]], RAD = 1 / 1024;
export const test = (x, y, c = DISCS) => 4 * (Math.min(...c.map(([a, b]) => (x - a) ** 2 + (y - b) ** 2)) - RAD * RAD);
export const gridMin = (n, c = DISCS) => { let m = Infinity; for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) m = Math.min(m, test(i / (n - 1), j / (n - 1), c)); return m; };
export function boxes(depth = 25) { // certified "real", proved "imaginary" at its midpoint, or "open" at the depth limit
  const out = [], stack = [[0, 0, 1, 1, 0]];
  while (stack.length) {
    const [x0, y0, x1, y1, d] = stack.pop(), near = (v, a, b) => (v < a ? a - v : v > b ? v - b : 0);
    const low = Math.min(...DISCS.map(([a, b]) => near(a, x0, x1) ** 2 + near(b, y0, y1) ** 2)), mx = (x0 + x1) / 2, my = (y0 + y1) / 2;
    const kind = low > RAD * RAD ? "real" : test(mx, my) < 0 ? "imaginary" : d >= depth ? "open" : "";
    if (kind) out.push({ x0, y0, x1, y1, d, kind }); else if (x1 - x0 > y1 - y0) stack.push([x0, y0, mx, y1, d + 1], [mx, y0, x1, y1, d + 1]); else stack.push([x0, y0, x1, my, d + 1], [x0, my, x1, y1, d + 1]);
  }
  return out.sort((a, b) => a.d - b.d);
}
function paint(g, s, X, Y, unit, [l, t, r1, b1]) { // boxes revealed so far, then the discs themselves
  const { ctx } = g; let shown = 0; ctx.lineWidth = 1;
  if (s.whole) for (const b of s.boxes) {
    if (b.d > s.age * 7) break; shown++;
    const x = X(b.x0), y = Y(b.y1), W = (b.x1 - b.x0) * unit, H = (b.y1 - b.y0) * unit; if (x > r1 || y > b1 || x + W < l || y + H < t) continue;
    const fresh = g.clamp(1 - (s.age * 7 - b.d) / 5);
    if (b.kind === "real" && W > 2) { ctx.fillStyle = g.phase(0.75, 0.04 + 0.25 * fresh); ctx.fillRect(x, y, W, H); }
    if (W + H > 2.5) { ctx.strokeStyle = b.kind === "real" ? g.phase(0.75, 0.38 + 0.6 * fresh) : b.kind === "open" ? "rgba(243,236,223,.35)" : g.phase(0, 0.7); ctx.strokeRect(x, y, W, H); }
  }
  for (const [a, b] of DISCS) { const x = X(a), y = Y(b), r = RAD * unit; if (x + r + 20 < l || x - r - 20 > r1 || y + r + 20 < t || y - r - 20 > b1) continue;
    if (r < 5) { if (s.whole && s.age > 1.4) g.glow(x, y, 16, 0, 0.9); continue; }
    const q = ctx.createRadialGradient(x, y, 0, x, y, r); q.addColorStop(0, g.phase(0, 0.95)); q.addColorStop(0.6, g.phase(0, 0.66)); q.addColorStop(0.92, g.phase(0, 0.26)); q.addColorStop(1, g.phase(0, 0)); ctx.fillStyle = q; ctx.beginPath(); ctx.arc(x, y, r, 0, 7); ctx.fill();
    g.ring(x, y, r, g.ink, 1.5); if (r > 34) { g.text("imaginary", x, r > 60 ? y - 4 : y + 5, { align: "center", color: g.ink, size: r > 60 ? 16 : 13 }); if (r > 60) g.text("grows or decays", x, y + 15, { align: "center", color: g.ink, size: 13 }); }
  }
  return shown;
}
const dive = (k, z) => (s) => { if (k !== s.focus && s.zoom > 1.5) { s.queue = [k, z]; s.goal = 0; } else { s.focus = k; s.goal = z; s.pan = [0, 0]; } };

export default {
  live: true, touch: "pan-y",
  controls: [
    { type: "button", label: "Dive to the first disc", act: dive(0, 5.5) }, { type: "button", label: "Dive to the second", act: dive(1, 5.5) }, { type: "button", label: "Whole square", act: (s) => { s.goal = 0; } },
    { id: "zoom", label: "Zoom", min: 0, max: 9, step: 0.01, value: 0, fmt: (v) => `${2 ** v < 10 ? (2 ** v).toFixed(1) : Math.round(2 ** v)}×`, act: (s) => { s.goal = null; } },
    { type: "choice", id: "n", label: "Grid of samples", value: 64, options: [[16, "16 × 16"], [32, "32 × 32"], [64, "64 × 64"]], act: (s) => { s.min = gridMin(s.n); } },
    { type: "toggle", id: "whole", label: "Test whole boxes", value: true, act: (s) => { s.age = still() ? 9 : 0; } },
  ],
  init(s) { s.boxes = boxes(); s.min = gridMin(64); s.focus = 0; s.pan = [0, 0]; s.age = still() ? 9 : 0.6; s.goal = null; },
  drag(s, g, dx, dy) { const u = Math.min(g.w, g.h) * 0.9; s.pan[0] -= dx / u; s.pan[1] += dy / u; },
  draw(g, s) {
    const { w, h } = g, { ctx } = g; s.age += g.dt;
    if (s.goal != null) { const z = s.zoom + (s.goal - s.zoom) * Math.min(1, 1.9 * g.dt); glide(s, "zoom", Math.abs(z - s.goal) < 0.01 || still() ? s.goal : z); if (s.zoom === s.goal) { s.goal = null; if (s.queue) { const [k, zz] = s.queue; s.queue = null; dive(k, zz)(s); } } else if (s.queue && s.zoom < 0.2) { const [k, zz] = s.queue; s.queue = null; dive(k, zz)(s); } }
    const Z = 2 ** s.zoom, unit = Math.min(w, h) * 0.9 * Z, F = DISCS[s.focus], home = 1 - g.clamp(s.zoom / 4), cx = F[0] + ((0.5 - F[0]) * home + s.pan[0]) / Z, cy = F[1] + ((0.5 - F[1]) * home + s.pan[1]) / Z;
    const X = (x) => w / 2 + (x - cx) * unit, Y = (y) => h / 2 - (y - cy) * unit;
    ctx.fillStyle = g.phase(0.75, 0.07); ctx.fillRect(X(0), Y(1), unit, unit); ctx.strokeStyle = "rgba(243,236,223,.35)"; ctx.lineWidth = 1; ctx.strokeRect(X(0), Y(1), unit, unit);
    s.used = paint(g, s, X, Y, unit, [0, 0, w, h]);
    const step = 1 / (s.n - 1), i0 = Math.max(0, Math.ceil((cx - w / 2 / unit) / step)), i1 = Math.min(s.n - 1, Math.floor((cx + w / 2 / unit) / step)), j0 = Math.max(0, Math.ceil((cy - h / 2 / unit) / step)), j1 = Math.min(s.n - 1, Math.floor((cy + h / 2 / unit) / step)), rr = Math.min(4, Math.max(1.1, step * unit * 0.12)); s.seen = Math.max(0, i1 - i0 + 1) * Math.max(0, j1 - j0 + 1);
    for (let i = i0; i <= i1; i++) for (let j = j0; j <= j1; j++) { const x = X(i * step), y = Y(j * step); if (rr > 2.5) g.glow(x, y, 18, 0.75, 0.8); g.dot(x, y, rr, rr > 2.5 ? g.ink : g.phase(0.75, 0.95)); if (rr > 3.5 && s.seen < 14) g.text("sampled: fine", x, y - 12, { size: 13, align: "center" }); }
    const lens = g.clamp(3 - s.zoom) * (s.whole ? g.clamp(s.age - 1.4) : 0); // two loupes on the whole-square view, 200 times closer
    if (lens > 0) [[0.19, 0.83], [0.8, 0.54]].forEach(([a, b], i) => { const [p, q] = DISCS[i], r = unit / Z * 0.15, x = w / 2 + (a - 0.5) * unit / Z, y = h / 2 - (b - 0.5) * unit / Z, u = unit / Z * 95, k = Math.atan2(y - Y(q), x - X(p)); if (s.zoom > 0.6) return;
      ctx.save(); ctx.globalAlpha = lens; for (const e of [1, -1]) g.line([[X(p), Y(q)], [x + e * r * Math.sin(k), y - e * r * Math.cos(k)]], "rgba(243,236,223,.45)", 1); g.dot(x, y, r, "#0f1a1f"); ctx.beginPath(); ctx.arc(x, y, r, 0, 7); ctx.clip(); paint(g, s, (v) => x + (v - p) * u, (v) => y - (v - q) * u, u, [x - r, y - r, x + r, y + r]); ctx.restore(); ctx.globalAlpha = lens; g.ring(x, y, r, g.ink, 1.5); ctx.globalAlpha = 1; });
  },
  read: (s) => [["Samples that look fine", `${(s.n * s.n).toLocaleString("en")} of ${(s.n * s.n).toLocaleString("en")}`, "still"], ["Lowest sample value", s.min.toFixed(8)], ["Value at a hidden centre", "\u22121/262144", "wrong"], ["Boxes used", s.whole ? s.used : "none"]],
  say: (s) => s.zoom > 4 ? s.seen ? "The nearest samples all report steady oscillation. Between them sits a disc where the frequencies turn imaginary, so the motion grows or dies away." : "Not one sample falls in this view. Yet inside the bright disc the frequencies are imaginary and the motion grows or dies away."
    : s.whole ? "Every sampled dot is fine. Testing whole boxes covers the ground between dots as well, and the splitting boxes close in on two hidden discs, shown in the lenses." : `All ${s.n * s.n} dots are fine, so a grid would report no trouble anywhere. Turn on the box test, or dive in.`,
};
