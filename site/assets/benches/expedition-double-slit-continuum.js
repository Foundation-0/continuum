// Two slits. Coupling γ gives stripe contrast V = (1-γ²)/(1+γ²) and, if a recorder keeps the record, path knowledge
// D = 2γ/(1+γ²). Sorting the dots by the recorder's answer splits ½(1+V cos φ) into two full patterns ½c²(1+cos φ), ½s²(1-cos φ).
import { raster, rng } from "./_g6.js";
export const contrast = (g) => (1 - g * g) / (1 + g * g), knowledge = (g, q = 1) => (2 * q * g) / (1 + g * g);
export const screen = (phi, g) => 0.5 * (1 + contrast(g) * Math.cos(phi));
export const sorted = (phi, g) => { const c2 = 1 / (1 + g * g); return [0.5 * c2 * (1 + Math.cos(phi)), 0.5 * (1 - c2) * (1 - Math.cos(phi))]; };
const DOTS = 3200, GRID = 480, SEP = 0.17, HALF = 0.5, WAVE = 0.032, DEEP = 0.62, K = (2 * Math.PI) / WAVE, COLS = 240, ROWS = 120; // lengths in screen widths
export const phaseAt = (x, depth = DEEP) => K * (Math.hypot(x - SEP / 2, depth) - Math.hypot(x + SEP / 2, depth));
export default {
  live: true,
  controls: [
    { id: "why", type: "choice", label: "What disturbs the wave", value: "watch", options: [["watch", "A recorder watches"], ["shake", "The slits shake"]] },
    { id: "g", label: "How strongly", min: 0, max: 1, step: 0.01, value: 0, fmt: (v) => `${Math.round(100 * v)}%` },
    { id: "sort", type: "toggle", label: "Sort the dots by the record", value: false },
    { type: "button", label: "Fire again", act: (s) => { s.n = 0; } },
  ],
  init(s) { const r = rng(8); s.d = Array.from({ length: DOTS }, () => [r(), r(), r(), r()]); s.n = 1100; s.split = 0;
    s.f = Array.from({ length: COLS * ROWS }, (_, i) => { const x = ((i % COLS) + 0.5) / COLS - HALF, y = ((Math.floor(i / COLS) + 0.5) / ROWS) * DEEP, a = Math.hypot(x - SEP / 2, y), b = Math.hypot(x + SEP / 2, y); return [1 / Math.sqrt(a + 0.02), 1 / Math.sqrt(b + 0.02), K * a, K * b]; }); s.phi = Float64Array.from({ length: GRID }, (_, i) => phaseAt((i + 0.5) / GRID - HALF)); },
  draw(g, s) {
    const { w, h } = g, V = contrast(s.g), watch = s.why === "watch", D = knowledge(s.g, watch ? 1 : 0), my = 34, H = Math.round(h * 0.46), y1 = my + H, half = w < 500; s.V = V; s.D = D; s.n = Math.min(DOTS, s.n + g.dt * 420); s.split += ((s.sort ? 1 : 0) - s.split) * Math.min(1, g.dt * 5);
    // The wave between the wall and the screen: brightness = intensity with contrast V, colour = phase, turning with time.
    raster(g, s, "im", 0, my, w, H, COLS, ROWS, (i, j, o) => { const [a, b, p, q] = s.f[j * COLS + i], I = a * a + b * b + 2 * V * a * b * Math.cos(p - q), re = a * Math.cos(p) + b * Math.cos(q), im = a * Math.sin(p) + b * Math.sin(q), t = Math.atan2(im, re) - g.t * 5, c = g.phaseRGB(t / 6.28318), crest = 0.62 + 0.38 * Math.cos(t); o[0] = c[0]; o[1] = c[1]; o[2] = c[2]; o[3] = g.clamp(I / 15) ** 0.9 * crest * 0.95; });
    const sx = [0.5 - SEP / 2, 0.5 + SEP / 2].map((u) => u * w), sl = w * 0.012; g.line([[0, my], [sx[0] - sl, my]], g.ink, 3); g.line([[sx[0] + sl, my], [sx[1] - sl, my]], g.ink, 3); g.line([[sx[1] + sl, my], [w, my]], g.ink, 3);
    for (const [i, x] of sx.entries()) { const jig = watch ? 0 : s.g * 5 * Math.sin(g.t * 37 + i * 2); g.glow(x + jig, my, 20, 0.05, 0.9); if (watch && s.g > 0.02) { g.ring(x, my - 14, 8, `rgba(243,236,223,${0.25 + 0.75 * s.g})`, 1.5); g.dot(x, my - 14, 3.2 * s.g + 1, `rgba(243,236,223,${0.25 + 0.75 * s.g})`); } }
    // Dots keep their own random numbers, so they slide into place when the pattern changes.
    const key = `${s.g}|${s.why}|${s.sort}`; if (s.key !== key) { s.key = key; const cdf = new Float64Array(GRID + 1); for (let i = 0; i < GRID; i++) cdf[i + 1] = cdf[i] + screen(s.phi[i], s.g); s.to = s.d.map(([u, v, y]) => { let a = 0, b = GRID, t = u * cdf[GRID]; while (b - a > 1) { const m = (a + b) >> 1; if (cdf[m] <= t) a = m; else b = m; } const x = (a + (t - cdf[a]) / (cdf[a + 1] - cdf[a])) / GRID, P = sorted(phaseAt(x - HALF), s.g), up = watch ? v < P[0] / (P[0] + P[1]) : v < 0.5; return [x, y, up ? 0 : 1]; }); if (!s.at) s.at = s.to.map((p) => [...p]); }
    const y2 = y1 + 10, S = h - y2 - 12, mid = 13, m = Math.min(1, g.dt * 7); g.line([[0, y1 + 3], [w, y1 + 3]], g.ink, 1.5);
    for (let i = 0; i < s.n | 0; i++) { const p = s.at[i], q = s.to[i]; p[0] += (q[0] - p[0]) * m; const band = p[1] * (S / 2 - mid) + (q[2] ? S / 2 + mid : 0), y = y2 + g.lerp(p[1] * S, band, s.split); g.ctx.fillStyle = s.split > 0.05 && watch ? g.phase(q[2] ? 0.72 : 0.03, 0.9) : "rgba(243,236,223,.78)"; g.ctx.fillRect(p[0] * w - 0.9, y - 0.9, 1.8, 1.8); }
    if (s.n < DOTS) { const q = s.at[s.n | 0]; if (q) g.glow(q[0] * w, y2 + q[1] * S * (1 - s.split) + s.split * S / 2, 16, 0.05, 1); }
    if (s.split > 0.5) { const tag = (t, y) => { g.text("", 0, 0, { size: 14 }); const tw = g.ctx.measureText(t).width; g.ctx.fillStyle = "rgba(10,9,17,.85)"; g.ctx.fillRect(8, y - 15, tw + 12, 21); g.text(t, 14, y, { size: 14, color: g.ink }); }; tag(watch ? "record says plus" : "no record: random half", y2 + 18); tag(watch ? "record says minus" : "the other half", y2 + S / 2 + mid + 18); }
    // Contrast against knowledge: a perfect record keeps the point on the arc.
    const r = half ? 46 : 66, cx = w - r - 30, cy = my + r + 26; g.ctx.fillStyle = "rgba(10,9,17,.84)"; g.ctx.beginPath(); g.ctx.roundRect(w - 8 - r - 62, cy - r - 20, r + 62, r + 46, 10); g.ctx.fill(); g.line([[cx, cy - r - 4], [cx, cy], [cx + r + 4, cy]], g.dim, 1); g.line(Array.from({ length: 31 }, (_, i) => [cx + r * Math.sin(i * Math.PI / 60), cy - r * Math.cos(i * Math.PI / 60)]), g.dim, 1.3); const px = cx + r * D, py = cy - r * V; g.line([[cx, cy], [px, py]], g.ink, 1.6); g.glow(px, py, 18, watch ? 0.75 : 0.25, 1); g.dot(px, py, 4); g.text("path known", cx + r + 4, cy + 17, { size: 13, align: "right" }); g.text("stripes", cx + 8, cy - r - 4, { size: 13 });
  },
  read: (s) => [["Stripe contrast", s.V.toFixed(2)], ["Path knowledge", s.D.toFixed(2)], ["Contrast² + knowledge²", (s.V * s.V + s.D * s.D).toFixed(2), s.V * s.V + s.D * s.D > 0.999 ? "still" : "moves"]],
  say: (s) => s.g < 0.08 ? "Dot by dot, single particles draw stripes, as if each one went through both slits. Now let a recorder watch, or shake the slits." : s.why === "watch" ? (s.sort ? "Sort the dots by what the recorder says and each half has stripes again. The two sets are shifted, and together they add up to the washed-out picture." : `The recorder now knows ${s.D > 0.95 ? "exactly" : "something about"} which slit was used, and the stripes ${s.V < 0.05 ? "are gone" : "fade by just that much"}. The point stays on the arc.`) : s.sort ? "Nobody wrote the shakes down, so there is nothing to sort by: both halves stay washed out." : "Shaking wipes the stripes out too, yet nobody learned the path: the point falls inside the arc. Fading alone proves nothing.",
};
