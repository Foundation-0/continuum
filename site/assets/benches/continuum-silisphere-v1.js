// A pile of n dots, bundled in groups of b. The marks are (groups, left over) = (⌊n/b⌋, n mod b).
// The map below colours every quantity and base by its marks alone: one column is one quantity,
// one slanted streak is one set of marks standing for many quantities.
import { again, ease, word, cap, box } from "./_g1.js";
export const marks = (n, b) => [Math.floor(n / b), n % b];
export const sameMarks = (q, r, nMax = 60, lo = 3, hi = 13) => { const out = []; for (let b = lo; b <= hi; b++) if (r < b && q * b + r <= nMax) out.push([q * b + r, b]); return out; };
const hue = (q, r) => (q * 0.382 + r * 0.0769) % 1, N = 61, B0 = 3, B1 = 13;
const go = (n, b) => (s) => { s.set("n", n); s.set("b", b); };

export default {
  controls: [
    { type: "button", label: "Ten, in base 7", act: go(10, 7) }, { type: "button", label: "Thirteen, in base 10", act: go(13, 10) },
    { id: "n", label: "How many dots", min: 0, max: 60, step: 1, value: 10 }, { id: "b", label: "Number base", min: B0, max: B1, step: 1, value: 7 },
  ],
  init(s) { s.at = Array.from({ length: N }, () => [0.5, 0.5, 0]); s.fresh = true; },
  draw(g, s) {
    const { w, h } = g, [q, r] = marks(s.n, s.b), H = hue(q, r), ink = g.phase(H), pad = 14, side = 30;
    // the map of all marks
    const mh = Math.min(h * 0.36, 200), cw = (w - pad - side - 10) / N, ch = (mh - 26) / (B1 - B0 + 1), mx = side + 6, my = h - mh; s.map = [mx, my, cw, ch];
    for (let b = B0; b <= B1; b++) for (let n = 0; n < N; n++) { const [u, v] = marks(n, b), hit = u === q && v === r; g.ctx.fillStyle = g.phase(hue(u, v), hit ? 1 : 0.32); g.ctx.fillRect(mx + n * cw, my + (b - B0) * ch, cw - (cw > 6 ? 1 : 0.4), ch - 1); }
    const twins = sameMarks(q, r);
    for (const [n, b] of twins) g.glow(mx + (n + 0.5) * cw, my + (b - B0 + 0.5) * ch, 20, H, 0.75);
    const X = mx + s.n * cw, Y = my + (s.b - B0) * ch; box(g, X - 2, my - 4, cw + 3, ch * 11 + 6, 3, null, g.ink, 1.2); box(g, X - 4, Y - 3, cw + 7, ch + 5, 3, null, g.ink, 2.5);
    g.text(String(B0), mx - 6, my + ch - 1, { size: 13, align: "right" }); g.text(String(B1), mx - 6, my + ch * 11, { size: 13, align: "right" });
    g.text("base", mx - 6, my + ch * 6, { size: 13, align: "right" }); g.text("0 dots", mx, h - 6, { size: 13 }); g.text("60 dots", mx + N * cw, h - 6, { size: 13, align: "right" });
    // the marks, as a machine meets them
    const top = my - 22, tile = Math.min(64, h * 0.12), wide = w > 560, tx = wide ? w - 2 * tile - 44 : w / 2 - tile - 4, ty = wide ? top * 0.42 - tile / 2 : 30;
    g.text("the marks", tx + tile + 4, ty - 12, { size: 14, align: "center" });
    [q, r].forEach((d, i) => { box(g, tx + i * (tile + 8), ty, tile, tile, 9, g.phase(H, 0.16), ink, 2); g.text(String(d), tx + i * (tile + 8) + tile / 2, ty + tile * 0.71, { size: tile * 0.6, mono: true, color: g.ink, align: "center" }); });
    if (wide) { g.text(`${q} full group${q === 1 ? "" : "s"},`, tx + tile + 4, ty + tile + 24, { size: 14, align: "center" }); g.text(`${r} left over`, tx + tile + 4, ty + tile + 42, { size: 14, align: "center" }); }
    // the pile: the same dots, only bundled differently
    const twin = s.b !== 10 && q < 10 && r < 10 && s.n > 0 ? q * 10 + r : -1, xe = wide ? tx - 30 : w - 16, x0 = 16, x1 = twin < 0 ? xe : (x0 + xe) / 2, y0 = wide ? 16 : ty + tile + 12, y1 = top - 22, cols = q + (r ? 1 : 0), c = Math.min((x1 - x0) / Math.max(cols * 1.25, 1), (y1 - y0) / s.b, 38), rad = c * 0.27;
    const left = (x0 + x1) / 2 - ((cols - 1) * c * 1.25) / 2, base = (y0 + y1) / 2 + ((s.b - 1) * c) / 2; let busy = false;
    const spot = (i) => { const k = Math.floor(i / s.b); return [left + k * c * 1.25, base - (i - k * s.b) * c]; };
    s.at.forEach((p, i) => { const [x, y] = i < s.n ? spot(i) : [(x0 + x1) / 2, y1 + 10], a = i < s.n ? 1 : 0; if (s.fresh || !g.w) { p[0] = x; p[1] = y; p[2] = a; return; } p[0] = ease(p[0], x, g.dt, 9); p[1] = ease(p[1], y, g.dt, 9); p[2] = ease(p[2], a, g.dt, 12); if (Math.abs(p[0] - x) > 0.3 || Math.abs(p[1] - y) > 0.3 || p[2] !== a) busy = true; });
    if (!busy) for (let k = 0; k < q; k++) box(g, left + k * c * 1.25 - c * 0.5, base - (s.b - 1) * c - c * 0.5, c, s.b * c, c * 0.5, null, g.faint, 1.2);
    s.at.forEach(([x, y, a], i) => { if (a < 0.02) return; g.glow(x, y, rad * 3.4, H, 0.95 * a); if (i < q * s.b) g.dot(x, y, rad * a, g.ink); else g.ring(x, y, rad * a, g.ink, 2); });
    g.text(`the pile: ${s.n}`, (x0 + x1) / 2, top - 2, { size: 14, align: "center", color: g.ink });
    if (twin >= 0) { // what a base-10 reader imagines on seeing these marks
      const n10 = q + (r ? 1 : 0), d = Math.min((xe - x1 - 14) / (n10 * 1.25), (y1 - y0) / 10, 38), l = (x1 + xe) / 2 - ((n10 - 1) * d * 1.25) / 2, e = (y0 + y1) / 2 + 4.5 * d;
      for (let i = 0; i < twin; i++) { const k = Math.floor(i / 10); g.ring(l + k * d * 1.25, e - (i % 10) * d, d * 0.27, g.phase(H, 0.75), 1.2); } g.text(`read in base 10: ${twin}`, (x1 + xe) / 2, top - 2, { size: 14, align: "center" }); }
    s.fresh = false; if (busy) again(s);
  },
  resize: (s) => { s.fresh = true; },
  down: (s) => pick(s), drag: (s) => pick(s), touch: "pan-y",
  read: (s) => { const [q, r] = marks(s.n, s.b); return [["Dots in the pile", s.n], ["Marks a machine sees", `${q} ${r}`], ["Other piles on this map with the same marks", sameMarks(q, r).length - 1]]; },
  say(s) {
    const [q, r] = marks(s.n, s.b), m = q * 10 + r, pile = `${cap(word(s.n))} dot${s.n === 1 ? "" : "s"} ${q < s.b ? "in base" : "in groups of"} ${s.b} ${s.n === 1 ? "is" : "are"} marked ${q} ${r}.`;
    if (s.b === 10) { const t = sameMarks(q, r).find(([, b]) => b !== 10 && b > q); return `${pile} ${t ? `Exactly the same marks also mean ${word(t[0])}, in base ${t[1]}: follow the bright streak.` : "Change the base: the pile stays and the marks change."}`; }
    return `${pile} ${r > 9 || q > 9 ? "The pile stays the same in every base. Only the marks change." : `That is exactly how ${word(m)} is written in base 10. A reader that sees only marks cannot tell them apart.`}`;
  },
};
function pick(s) { const [x, y, cw, ch] = s.map || []; if (!cw || s.pointer.y < y - 12) return; const c = (v, a, b) => Math.min(b, Math.max(a, v)); s.set("n", c(Math.floor((s.pointer.x - x) / cw), 0, 60)); s.set("b", c(B0 + Math.floor((s.pointer.y - y) / ch), B0, B1)); }
