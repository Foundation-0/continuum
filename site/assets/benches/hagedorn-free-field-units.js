// Roots of P(y) = (1-y²)³ - [s(y²+y⁴) + v(6y⁴-2y⁶) + 4f y³] in the complex plane, over a phase portrait of P(y)/y³.
// Radius r is drawn at r/(1+r), so y → 1/y is a reflection in the unit circle. Roots mirror exactly when v = 1.
import { glide } from "./_g2.js";
export const coeffs = (s, v, f) => [1, 0, -3 - s, -4 * f, 3 - s - 6 * v, 0, 2 * v - 1];
export const zOf = (y, s, v, f) => (s * (y ** 2 + y ** 4) + v * (6 * y ** 4 - 2 * y ** 6) + 4 * f * y ** 3) / (1 - y * y) ** 3;
export const palindrome = (s, v, f) => coeffs(s, v, f).every((c, i, a) => c === a[6 - i]);
export function critical(s, v, f) { if (!(s + v + f)) return NaN; let a = 0, b = 1; for (let i = 0; i < 60; i++) { const m = (a + b) / 2; if (coeffs(s, v, f).reduceRight((q, c) => q * m + c, 0) > 0) a = m; else b = m; } return a; }
export function roots(c, z = Array.from({ length: 6 }, (_, k) => [1.1 * Math.cos(k * 1.047 + 0.4), 1.1 * Math.sin(k * 1.047 + 0.4)]), turns = 200) {
  const lead = c[6]; z = z.map((q) => [...q]);
  for (let t = 0; t < turns; t++) { let step = 0; for (let i = 0; i < 6; i++) { const [x, y] = z[i]; let a = lead, b = 0; for (let k = 5; k >= 0; k--) [a, b] = [a * x - b * y + c[k], a * y + b * x]; let p = lead, q = 0; for (let j = 0; j < 6; j++) if (j !== i) { const u = x - z[j][0], v = y - z[j][1]; [p, q] = [p * u - q * v, p * v + q * u]; } const n = p * p + q * q || 1e-30, dx = (a * p + b * q) / n, dy = (b * p - a * q) / n; z[i] = [x - dx, y - dy]; step = Math.max(step, Math.hypot(dx, dy)); } if (step < 1e-13) break; }
  return z;
}
const SIZE = 260, recipe = (v) => (s) => ["s", "v", "f"].forEach((k, i) => s.set(k, v[i])), R = (id, label, value) => ({ id, label, min: 0, max: 6, step: 1, value }), cinv = ([x, y]) => { const n = x * x + y * y; return [x / n, -y / n]; };

export default {
  live: true,
  controls: [R("s", "Scalars", 6), R("v", "Vectors", 1), R("f", "Fermions", 4), { type: "button", label: "Perfect mirror (6, 1, 4)", act: recipe([6, 1, 4]) }, { type: "button", label: "Broken mirror (2, 3, 3)", act: recipe([2, 3, 3]) }],
  init(s, g) { s.n = [s.s, 2.6, s.f]; s.key = ""; s.lut = Array.from({ length: 256 }, (_, i) => g.phaseRGB(i / 256)); s.tile = null; },
  drag() {},
  draw(g, s) {
    const { w, h, ctx } = g, cx = w / 2, cy = h / 2, D = Math.min(w, h) / 2 - 8, want = [s.s, s.v, s.f]; s.n = s.n.map((x, i) => glide(x, want[i], g.dt, 3)); const key = s.n.join();
    if (key !== s.key) { s.key = key; const c = coeffs(...s.n); let z = roots(c, s.z, 60); if (z.some((q) => !Number.isFinite(q[0] + q[1]))) z = roots(c); s.z = z; paint(s, c); }
    ctx.imageSmoothingEnabled = true; ctx.save(); ctx.beginPath(); ctx.arc(cx, cy, D, 0, 7); ctx.clip(); ctx.drawImage(s.tile, cx - D, cy - D, 2 * D, 2 * D); ctx.restore();
    const at = ([x, y]) => { const r = Math.hypot(x, y), k = r > 1e6 ? 1 : r / (1 + r); return [cx + (x / (r || 1)) * k * D, cy - (y / (r || 1)) * k * D]; };
    g.ring(cx, cy, D, g.faint, 1); g.line([[cx - D, cy], [cx + D, cy]], g.faint, 1); g.ring(cx, cy, D / 2, "rgba(243,236,223,.16)", 9); g.ring(cx, cy, D / 2, g.ink, 1.8);
    s.off = 0; for (const q of s.z) { const m = cinv(q), a = at(m), d = s.z.reduce((b, p) => { const e = at(p); return Math.min(b, Math.hypot(e[0] - a[0], e[1] - a[1])); }, 1e9), hit = d < 2.5; s.off = Math.max(s.off, d); g.line([at(q), a], hit ? "rgba(243,236,223,.75)" : "rgba(243,236,223,.3)", hit ? 1.6 : 1); g.ring(...a, 9, hit ? g.ink : g.phase(0.25), 2); }
    for (const q of s.z) { const [x, y] = at(q), pulse = s.off < 2.5 ? 1 + 0.25 * Math.sin(g.t * 2.5) : 1; g.glow(x, y, 30 * pulse, 0.02, 0.9); g.dot(x, y, 5, g.ink); }
    const e = critical(...s.n); if (Number.isFinite(e)) { const [x, y] = at([e, 0]); g.ring(x, y, 14, g.ink, 1.5); const label = "critical point"; g.line([[x, y + 14], [x, y + 30]], g.ink, 1.2); g.text(label, x, y + 45, { align: "center", color: g.ink }); }
    const p = s.pointer; if (p.over || p.down) { const u = (p.x - cx) / D, v = (cy - p.y) / D, r = Math.hypot(u, v); if (r < 0.985 && r > 0.02) { const k = 1 / (1 - r), q = [u * k, v * k], a = at(q), b = at(cinv(q)); g.dash(a, b, g.ink, 1.5); g.ring(...a, 6, g.ink, 1.5); g.ring(...b, 6, g.ink, 1.5); } }
    if (w > 640) { g.text("small numbers", cx, cy - D * 0.2, { size: 13, align: "center" }); g.text("star: a solution", 12, 24, { color: g.ink }); g.text("ring: its reciprocal", 12, 43); g.text("circle: size 1", w - 12, 24, { align: "right" }); } else if (h > w + 40) { g.text("star: a solution", 8, 20, { color: g.ink }); g.text("ring: its reciprocal", w - 8, 20, { align: "right" }); g.text("bright circle: numbers of size 1", w / 2, h - 10, { align: "center" }); }
  },
  read: (s) => { const e = critical(s.s, s.v, s.f), ok = Number.isFinite(e); return [["Critical point", ok ? e.toFixed(6) : "none"], ["Its reciprocal", ok ? (1 / e).toFixed(6) : "none"], ["z(y) + z(1/y)", ok ? 2 * s.v : "0"], ["Mirror", s.s + s.v + s.f && palindrome(s.s, s.v, s.f) ? "perfect" : "broken", palindrome(s.s, s.v, s.f) ? "still" : "moves"]]; },
  say: (s) => !(s.s + s.v + s.f) ? "An empty recipe has nothing to count. Add a particle." : s.v === 1 ? "With exactly one vector, every solution has its reciprocal among the solutions. Each ring closes on a star. Change scalars or fermions and it still holds." : `With ${s.v || "no"} vectors the mirror is broken. The pink rings are reciprocals that miss the stars. Set vectors to 1.`,
};
function paint(s, c) {
  s.tile ||= new OffscreenCanvas(SIZE, SIZE); const q = s.tile.getContext("2d"), im = q.createImageData(SIZE, SIZE), d = im.data;
  for (let j = 0, o = 0; j < SIZE; j++) for (let i = 0; i < SIZE; i++, o += 4) { const u = (2 * i + 1) / SIZE - 1, v = 1 - (2 * j + 1) / SIZE, r = Math.hypot(u, v); if (r >= 1) continue; const k = 1 / (1 - r), x = u * k, y = v * k; let a = c[6], b = 0; for (let n = 5; n >= 0; n--) { const t = a * x - b * y + c[n]; b = a * y + b * x; a = t; }
    const rgb = s.lut[(((Math.atan2(b, a) - 3 * Math.atan2(v, u)) / 6.283185307 + 4) * 256) & 255], m = -1.6 * Math.log2(Math.hypot(a, b) / (1 + k * k * r * r) ** 3 + 1e-12), l = 0.13 + 0.3 * (m - Math.floor(m)) ** 1.5; d[o] = rgb[0]; d[o + 1] = rgb[1]; d[o + 2] = rgb[2]; d[o + 3] = 255 * l; }
  q.putImageData(im, 0, 0);
}
