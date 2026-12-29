// The free-theory counting function z(y) reaches 1 exactly at y = 2 - √3. Simplified picture: each bubble climbs one
// step further with chance z, so the pile's mean height is the geometric sum 1/(1 - z), which has no limit at z = 1.
import { glide } from "./_g2.js";
export const Y_H = 2 - Math.sqrt(3);
export const kinds = (y) => { const d = (1 - y * y) ** 3; return [(6 * (y ** 2 + y ** 4)) / d, (6 * y ** 4 - 2 * y ** 6) / d, (16 * y ** 3) / d]; };
export const zOf = (y) => kinds(y).reduce((a, b) => a + b, 0);
const HUES = [0.02, 0.75, 0.5], CAP = 900, TOP = 0.33, critical = (y) => Math.abs(zOf(y) - 1) < 1e-9, go = (v) => (s) => s.set("y", v);

export default {
  live: true,
  controls: [
    { id: "y", label: "Heat", min: 0.05, max: TOP, step: 0.001, value: 0.258, fmt: (v) => v.toFixed(4) },
    { type: "button", label: "Cool", act: go(0.18) }, { type: "button", label: "Exactly critical", act: go(Y_H) }, { type: "button", label: "Past the point", act: go(0.3) },
  ],
  init(s) { s.p = []; s.owed = 0; s.warm = 260; s.shown = s.y; }, resize(s) { s.warm = Math.max(s.warm, 0); },
  drag(s, g, dx) { s.set("y", g.clamp(s.y + (dx / g.w) * 0.35, 0.05, TOP)); },
  draw(g, s) {
    const { w, h, ctx } = g, wide = w > 560, z = zOf(s.y), box = wide ? [18, 16, w * 0.54, h - 34] : [12, 14, w - 24, h * 0.56], [bx, by, bw, bh] = box, STEPS = 15, row = bh / STEPS, mix = kinds(s.y), total = z;
    const tick = (dt) => {
      s.owed += dt * 85; while (s.owed > 1) { s.owed--; if (s.p.length < CAP) { let q = Math.random() * total, k = 0; while (k < 2 && q > mix[k]) q -= mix[k++]; s.p.push({ n: 0, x: Math.random(), k, a: Math.random() * 7, r: 2.5 + 4 * Math.random() ** 2, v: 2.4 + Math.random() }); } }
      const born = []; s.p = s.p.filter((p) => { const was = Math.floor(p.n); p.n += dt * p.v; if (Math.floor(p.n) === was) return true; if (p.n >= STEPS) return false; if (z > 1 && Math.random() < (z - 1) * 1.6 && s.p.length + born.length < CAP) born.push({ ...p, n: Math.floor(p.n) + 0.95 * Math.random(), v: 2.4 + Math.random(), x: (p.x + 0.4 * Math.random() - 0.2 + 1) % 1, a: Math.random() * 7 }); return Math.random() < z; }); s.p.push(...born);
    };
    for (; s.warm > 0; s.warm--) tick(1 / 30); tick(g.dt);
    const hot = g.clamp((z - 0.6) / 0.5), q = ctx.createLinearGradient(0, by + bh, 0, by); q.addColorStop(0, g.phase(0.02, 0.1 + 0.28 * hot)); q.addColorStop(1, g.phase(0.02, 0.12 * hot * hot)); ctx.fillStyle = q; ctx.fillRect(bx, by, bw, bh);
    for (const p of s.p) { const x = bx + 10 + p.x * (bw - 20) + 5 * Math.sin(p.a + p.n * 2), y = by + bh - p.n * row, k = Math.min(1, p.n * 3, (STEPS - p.n) * 1.5); g.ring(x, y, p.r, g.phase(HUES[p.k], 0.85 * k), 1.2); g.glow(x, y, p.r * 3, HUES[p.k], 0.5 * k); }
    g.line([[bx, by], [bx, by + bh], [bx + bw, by + bh], [bx + bw, by]], g.dim, 2);
    const mean = 1 / (1 - z); if (z < 1 && mean < STEPS) { const y = by + bh - mean * row; g.line([[bx, y], [bx + bw, y]], g.ink, 1.4); const tag = "average height, 1/(1 − z)"; ctx.font = "13px 'Source Serif 4', Georgia, serif"; const tw = ctx.measureText(tag).width; ctx.fillStyle = "rgba(10,9,17,.72)"; ctx.fillRect(bx + 8, y - 22, tw + 12, 19); g.text(tag, bx + 14, y - 8, { size: 13, color: g.ink }); }
    const f = wide ? g.frame(w * 0.655, h * 0.13, w * 0.31, h * 0.6, [0, TOP], [0, 2]) : g.frame(34, h * 0.65, w - 56, h * 0.35 - 56, [0, TOP], [0, 2]);
    g.axes(f); g.text("z", f.x + 8, f.y + 4, { base: "top", color: g.ink, size: 16 }); g.text("heat, y", f.x + f.w, f.y + f.h + 17, { size: 13, align: "right" });
    g.dash([f.x, f.Y(1)], [f.x + f.w, f.Y(1)], g.dim); g.dash([f.X(Y_H), f.y + f.h], [f.X(Y_H), f.Y(1)], g.dim); g.text("1", f.x - 8, f.Y(1), { align: "right", base: "middle", size: 14 }); g.text("2 − √3", f.X(Y_H) - 6, f.y + f.h - 8, { align: "right", size: 14, color: g.ink });
    let base = Array.from({ length: 81 }, (_, i) => [(i * TOP) / 80, 0]); [0, 2, 1].forEach((k) => { const top = base.map(([y, v]) => [y, v + kinds(y)[k]]), P = (a) => a.map(([y, v]) => [f.X(y), f.Y(Math.min(2.05, v))]); g.fill([...P(top), ...P(base).reverse()], g.phase(HUES[k], 0.3)); base = top; });
    g.plot(f, (y) => Math.min(2.05, zOf(y)), 0, TOP, g.ink, 2); const px = f.X(s.y), py = f.Y(Math.min(2.05, z)); g.glow(px, py, 28, 0.02, 1); g.dot(px, py, 5.5, g.ink);
    [["scalars", 0], ["fermions", 2], ["vectors", 1]].forEach(([t, k], i) => { const x = wide ? f.x + 6 : 34 + (i * (w - 56)) / 3, y = wide ? h * 0.83 + i * 21 : h - 9; g.dot(x + 4, y - 5, 4.5, g.phase(HUES[k])); g.text(t, x + 14, y, { size: 14 }); });
  },
  read: (s) => { const z = zOf(s.y); return [["Counting function z", critical(s.y) ? "1 exactly" : z.toFixed(4), z < 1 && !critical(s.y) ? "still" : "moves"], ["Average height 1/(1 − z)", z < 1 && !critical(s.y) ? (1 / (1 - z)).toFixed(1) : "no limit"], ["Critical heat 2 − √3", Y_H.toFixed(6)]]; },
  say: (s) => { const z = zOf(s.y); return critical(s.y) ? "This is the exact boiling point. Each step up is as full as the one below, so the pile has no top." : z > 1 ? "Past the point, every bubble breeds more than one successor. The count has no limit and the vessel floods." : z > 0.8 ? "Close to the boiling point. A little more heat makes the pile of vibrations shoot up. This is a simplified picture of the counting." : "Cool. Each step holds fewer vibrations than the one below, so the pile stays small. Turn up the heat."; },
};
