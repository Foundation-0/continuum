// Three contests between six numbers: twelve points on a ball (smallest squared chord), seeds turned by
// the number's fractional part (smallest gap round the circle), and how many levels eight switches can name.
import { TAU, turn, still, label, unit } from "./_g3.js";
import { PHI } from "../math.js";

const plastic = (() => { let x = 1.3; for (let i = 0; i < 60; i++) x = Math.cbrt(x + 1); return x; })(); // the root of x³ = x + 1
export const RIVALS = [["φ", PHI], ["π", Math.PI], ["e", Math.E], ["√2", Math.SQRT2], ["1+√2", 1 + Math.SQRT2], ["plastic", plastic]], LEVELS = [55, 129, 60, 25, 41, 15];
export const chord2 = (b) => Math.min(4 / (1 + b * b), 2 - (2 * b) / (1 + b * b));
export const gap = (b, N) => { let m = 1, at = 1; for (let q = 1; q < N; q++) { const f = Math.abs(q * b - Math.round(q * b)); if (f < m) { m = f; at = q; } } return { m, at }; };
export const twelve = (b) => [0, 1, 2].flatMap((c) => [1, -1].flatMap((s) => [1, -1].map((t) => { const v = [0, 0, 0]; v[(c + 1) % 3] = s; v[(c + 2) % 3] = t * b; return unit(v); })));
export const score = (arena, i, N) => (arena === "ball" ? chord2(RIVALS[i][1]) : arena === "seeds" ? gap(RIVALS[i][1], N).m : LEVELS[i]);
export const winners = (arena, N) => { const S = RIVALS.map((_, i) => score(arena, i, N)), m = Math.max(...S); return S.map((x, i) => (x > m - 1e-9 ? i : -1)).filter((i) => i >= 0); };
const hue = (i) => i / 6;

export default {
  live: true,
  controls: [
    { type: "choice", id: "arena", label: "Contest", value: "seeds", options: [["seeds", "Spinning seeds"], ["ball", "Twelve points"], ["levels", "Eight switches"]], act: (s) => { s.age = 0; } },
    { type: "choice", id: "who", label: "Number", value: 0, options: RIVALS.map(([n], i) => [i, n]), act: (s) => { s.age = 0; } },
    { id: "pow", label: "How many seeds", min: 3, max: 8, step: 1, value: 6, fmt: (v) => String(2 ** v) },
  ],
  init(s) { s.age = still() ? 9 : 0.9; s.yaw = 0.4; s.pitch = 0.35; s.ang = RIVALS[0][1] % 1; },
  down(s) { for (const [i, y] of s.rows || []) if (Math.abs(s.pointer.y - y) < 14 && s.pointer.x > s.rx - 10) s.set("who", i); },
  drag(s, g, dx, dy) { if (s.arena === "ball") turn(s, g, dx, dy); },
  draw(g, s) {
    const { w, h, ctx } = g, wide = w > 540, cx = wide ? w * 0.33 : w / 2, R = wide ? Math.min(w * 0.29, h * 0.42) : Math.min(w * 0.4, h * 0.265, (h - 74 - 17 * (s.arena === "levels" ? 7 : 6)) / 2), cy = wide ? h / 2 : R + 22, [, b] = RIVALS[s.who], N = 2 ** s.pow, H = hue(s.who); s.age += g.dt;
    if (s.arena === "seeds") {
      let d = (b % 1) - s.ang; d -= Math.round(d); s.ang += d * (still() ? 1 : Math.min(1, g.dt * 7)); const at = (j, r) => [cx + r * Math.sin(TAU * j * s.ang), cy - r * Math.cos(TAU * j * s.ang)], { m, at: q } = gap(b, N);
      g.ring(cx, cy, R, g.faint, 1); for (let j = 0; j < N; j++) { const a = at(j, R), c = at(j, R - 9); g.line([c, a], g.phase(H, 0.9), 1); const r = Math.sqrt((j + 0.7) / N) * (R - 26), [x, y] = at(j, r); g.glow(x, y, Math.max(6, R / Math.sqrt(N) * 0.95), H, 0.95); g.dot(x, y, 1.6, g.ink); }
      const t = (j) => TAU * ((j * s.ang) % 1), a0 = t(0), a1 = t(q); let da = a1 - a0; if (da > Math.PI) da -= TAU; const mid = a0 + da / 2; g.fill([[cx, cy], [cx + (R + 8) * Math.sin(a0), cy - (R + 8) * Math.cos(a0)], [cx + (R + 8) * Math.sin(a0 + da), cy - (R + 8) * Math.cos(a0 + da)]], "rgba(243,236,223,.32)"); g.line([[cx, cy], at(0, R + 8)], g.ink, 1); g.line([[cx, cy], at(q, R + 8)], g.ink, 1); label(g, "smallest gap", cx + (R + 12) * Math.sin(mid) + 6, cy - (R + 2) * Math.cos(mid), { size: 13, color: g.ink, align: "left" });
    } else if (s.arena === "ball") {
      if (!s.pointer.down && !still()) s.yaw += g.dt * 0.2; const V = g.view3(cx, cy, R * 0.92, s.yaw, s.pitch, 1e6), D = chord2(b), cap = Math.asin(Math.sqrt(D) / 2) * Math.min(1, s.age / 1.3), P = twelve(b);
      const q = ctx.createRadialGradient(cx - R * 0.3, cy - R * 0.35, R * 0.05, cx, cy, R * 0.92); q.addColorStop(0, "rgba(176,168,200,.34)"); q.addColorStop(0.8, "rgba(120,112,150,.12)"); q.addColorStop(1, "rgba(200,190,230,.3)"); g.dot(cx, cy, R * 0.92, q);
      for (const v of P) { const e = unit(Math.abs(v[0]) < 0.9 ? [0, v[2], -v[1]] : [-v[2], 0, v[0]]), f = [v[1] * e[2] - v[2] * e[1], v[2] * e[0] - v[0] * e[2], v[0] * e[1] - v[1] * e[0]], c = Math.cos(cap), d = Math.sin(cap); let seen = false;
        const pts = Array.from({ length: 72 }, (_, k) => { const u = (k * TAU) / 72, p = V(v.map((x, i) => c * x + d * (Math.cos(u) * e[i] + Math.sin(u) * f[i]))); if (p[2] > 0) { seen = true; return p; } const k0 = (R * 0.92) / (Math.hypot(p[0] - cx, p[1] - cy) || 1); return [cx + (p[0] - cx) * k0, cy + (p[1] - cy) * k0]; }); // the part behind the ball is folded onto its rim
        if (seen) { g.fill(pts, g.phase(H, 0.2)); g.line(pts, g.phase(H), 1.8, true); } }
      if (s.age > 1.3) for (let i = 0; i < 12; i++) for (let j = i + 1; j < 12; j++) { const c = P[i].map((x, k) => x + P[j][k]), d2 = P[i].reduce((a, x, k) => a + (x - P[j][k]) ** 2, 0); if (d2 < D + 1e-9) { const p = V(unit(c)); if (p[2] > 0) g.glow(p[0], p[1], 13, H, 1); } }
    } else { // 256 patterns of eight switches; the base can name only some different levels
      const c = 16, z = (2 * R) / c, lit = LEVELS[s.who] * Math.min(1, s.age / 0.8); for (let i = 0; i < 256; i++) { const x = cx - R + ((i % c) + 0.5) * z, y = cy - R + (Math.floor(i / c) + 0.5) * z; if (i < lit) { g.glow(x, y, z * 0.85, H, 1); g.dot(x, y, 2, g.ink); } else g.ring(x, y, z * 0.2, "rgba(200,190,215,.3)", 1); }
    }
    // The scoreboard.
    const S = RIVALS.map((_, i) => score(s.arena, i, N)), win = winners(s.arena, N), all = s.arena === "levels" ? [...S, 256] : S, top = Math.max(...all), rx = (s.rx = wide ? w * 0.7 : 16), nw = 58, rw = w - rx - nw - 74, y0 = wide ? h * 0.2 : cy + R + 46, st = Math.min(wide ? h * 0.1 : 34, (h - y0 - 6) / all.length); s.rows = RIVALS.map((_, i) => [i, y0 + i * st]); s.bar ||= [];
    g.text(s.arena === "seeds" ? "smallest gap, in turns" : s.arena === "ball" ? "squared distance to neighbour" : "levels it can name", rx, y0 - st * 0.7 - 2, { size: 13 });
    all.forEach((v, i) => { const y = y0 + i * st, you = i === s.who, best = i < 6 && win.includes(i); s.bar[i] = (s.bar[i] ?? 0) + (v / top - (s.bar[i] ?? 0)) * (still() ? 1 : Math.min(1, g.dt * 6)); g.text(i < 6 ? RIVALS[i][0] : "binary", rx, y + 5, { size: 15, color: you ? g.ink : g.dim, weight: you ? 700 : 400 }); ctx.fillStyle = i < 6 ? g.phase(hue(i), you ? 0.95 : 0.4) : "rgba(243,236,223,.5)"; ctx.fillRect(rx + nw, y - 5, Math.max(2, rw * s.bar[i]), 10); if (best) g.glow(rx + nw + rw * s.bar[i], y, 18, hue(i), 1); g.text(s.arena === "levels" ? v : v.toFixed(s.arena === "ball" ? 3 : 4), w - 12, y + 5, { size: 14, mono: true, align: "right", color: best ? g.ink : g.dim }); });
    s.win = win;
  },
  read: (s) => { const names = (a) => a.map((i) => RIVALS[i][0]).join(" and "); return [["Best on the ball", names(winners("ball"))], [`Best with ${2 ** s.pow} seeds`, names(winners("seeds", 2 ** s.pow))], ["Best of the six on eight switches", names(winners("levels"))]]; },
  say(s) { const [n] = RIVALS[s.who], won = s.win.includes(s.who), N = 2 ** s.pow, top = s.win.map((i) => RIVALS[i][0]).join(" and ");
    if (s.arena === "ball") return s.who === 0 ? "At the golden proportion twelve points sit as far apart as twelve points ever can. Thirty contacts light up at once." : `With ${n} the caps touch sooner, so the twelve points are more crowded than at the golden proportion.`;
    if (s.arena === "levels") return s.who === 0 ? "Eight switches make 256 patterns, but base φ can name only 55 different levels with them. Ordinary binary names all 256." : `With eight bits of storage, ${n === "plastic" ? "the plastic number" : `base ${n}`} names ${LEVELS[s.who]} levels. ${won ? "That beats the other five here, but binary still names 256." : "Binary names 256."}`;
    return won ? `Each seed turns by the same fraction of a circle. With ${N} seeds, ${n === "plastic" ? "the plastic number" : n} leaves the widest smallest gap${s.win.length > 1 ? ", tied with another" : ""}. Change the count and the winner may change.` : `With ${N} seeds the crown goes to ${top}, not ${n === "plastic" ? "the plastic number" : n}. ${s.who === 0 ? "The golden ratio is good here, but not always best." : "Look for the two closest spokes."}`; },
};
