// How a warning number fades on the way to collapse. A power grid follows C·√gap (measured C); the tidy guess says it
// fades like the gap itself. A signed ring network does fade in a straight line, and there the browser's own doubles lose the sign.
import { cholesky, glide, raise, sci, still } from "./_g4.js";
export const GRID = { g14: 7.46, g30: 0.698 }, warning = (which, gap) => (which === "ring" ? (3 / 13) * gap : GRID[which] * Math.sqrt(gap)), BLUR = 6e-15; // the grid blur level is a sketch, not a measurement
export const ORDERS = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
// The corner entry 3/5 − (3/13)(1 + 2^−p) = (24·2^p − 15)/(65·2^p), rounded once from its exact value.
export const corner = (p) => Number(((24n * 2n ** BigInt(p) - 15n) << 80n) / (65n * 2n ** BigInt(p))) / 2 ** 80;
export function ringVerdicts(p) { // one table, six orders of its rows, at distance 2^−p. The truth is always "unstable"
  const A = [[8 / 5, -1, 0], [-1, 8 / 5, -3 / 5], [0, -3 / 5, corner(p)]]; return ORDERS.map((o) => cholesky(o.map((i) => o.map((j) => A[i][j]))));
}
const END = 34, gapOf = (s) => (s.which === "ring" ? 2 ** -Math.round(s.p * Math.log2(10)) : 10 ** -s.p);
const move = (s) => { if (s.f) s.set("p", Math.min(END, Math.max(0.5, s.f.invX(s.pointer.x)))); };

export default {
  live: true,
  controls: [
    { type: "choice", id: "which", label: "System", value: "g14", options: [["g14", "14-bus power grid"], ["g30", "30-bus grid"], ["ring", "Ring network"]], act: (s) => { s.go = null; s.set("p", s.which === "ring" ? 15.65 : 16); } },
    { id: "p", label: "Distance left before collapse", min: 0.5, max: END, step: 0.05, value: 1, fmt: (v) => `1 in 10${raise(v.toFixed(0))}`, act: (s) => { s.go = null; } },
    { type: "button", label: "Fly to the edge", act: (s) => { s.set("p", 0.5); s.go = s.which === "ring" ? 18 : 31; } },
  ],
  init(s) { s.go = 16; s.see = 1; }, down(s) { s.go = null; move(s); }, drag: move,
  draw(g, s) {
    if (s.go != null) { glide(s, "p", Math.min(s.go, still() ? s.go : s.p + g.dt * (s.which === "ring" ? 5 : 7))); if (s.p >= s.go) s.go = null; }
    const { w, h, ctx } = g, gap = gapOf(s), ring = s.which === "ring", split = Math.round(h * 0.42), y = Math.log10(warning(s.which, gap)); s.see += (s.p - s.see) * Math.min(1, 8 * g.dt);
    if (!ring) { // the fold: load against state, always magnified so the operating point stays in view
      const cx = w * 0.8, cy = split * 0.52, W = w * 0.62, H = split * 0.28, X = (d) => cx - d * W * 0.55, pts = []; for (let i = -60; i <= 60; i++) { const t = (i / 60) * 1.3; pts.push([X(t * t), cy - t * H]); }
      const q = ctx.createLinearGradient(cx, 0, w, 0); q.addColorStop(0, "rgba(255,158,56,.2)"); q.addColorStop(1, "rgba(255,158,56,.03)"); ctx.fillStyle = q; ctx.fillRect(cx, 0, w - cx, split);
      for (let k = Math.floor(s.p) - 1; k <= Math.floor(s.p) + 3; k++) { const x = X(10 ** (s.p - k)); if (x < -20 || x > cx) continue; const a = Math.min(1, (cx - x) / 60); ctx.globalAlpha = a; g.line([[x, 34], [x, split - 26]], g.faint, 1); if (cx - x > 40 && x > 24 && x < w - 60) g.text(`10${raise(-k)}`, x, split - 10, { size: 13, align: "center", mono: true }); ctx.globalAlpha = 1; }
      g.line(pts.slice(60), g.ink, 2.4); ctx.save(); ctx.setLineDash([4, 6]); g.line(pts.slice(0, 61), g.dim, 1.6); ctx.restore(); g.glow(X(1), cy - H, 30, 0.75, 1); g.dot(X(1), cy - H, 5, g.ink); g.arrow(X(1) + 12, cy - H + 1, X(1) + 46, cy - H * 0.93, g.phase(0.75), 1.6, 8);
      g.text("working grid", X(1), cy - H + 28, { align: "center", color: g.ink }); g.text("collapse", w - 8, 24, { color: g.phase(0), size: w < 420 ? 14 : 15, align: "right" }); g.text("load \u2192", 12, split - 10, { size: 13 });
    } else {
      const V = ringVerdicts(Math.round(s.p * Math.log2(10))), r = Math.min(split * 0.27, w * 0.13), cx = w < 460 ? w * 0.2 : w * 0.22, cy = split * 0.52, N = [0, 1, 2, 3].map((i) => [cx + r * Math.sin((i * Math.PI) / 2), cy - r * Math.cos((i * Math.PI) / 2)]); s.wrong = V.filter((v) => v.ok).length;
      N.forEach((p, i) => { const q = N[(i + 1) % 4], bad = i === 3; g.line([p, q], bad ? g.phase(0) : g.ink, bad ? 3 : 1.8); }); N.forEach(([x, yy], i) => { const a = g.t * 2 + i * 0.08; g.glow(x, yy, 20, 0.5, 0.7); g.dot(x, yy, 11, "#17131f"); g.ring(x, yy, 11, g.ink, 1.3); g.line([[x, yy], [x + 9 * Math.cos(a), yy + 9 * Math.sin(a)]], g.ink, 1.5); });
      g.text("one risky link", cx, split - 12, { align: "center", size: 13, color: g.phase(0) });
      const x0 = w * 0.42, rh = (split - 46) / 6; g.text(w < 460 ? "Same table, six row orders" : "The same table, checked in six row orders", x0, 24, { color: g.ink, size: w < 460 ? 13 : 15 });
      V.forEach((v, i) => { const yy = 42 + rh * (i + 0.5); g.text(ORDERS[i].map((k) => k + 2).join(" "), x0, yy + 5, { mono: true }); g.glow(x0 + 62, yy, 15, v.ok ? 0.25 : 0.75, 1); g.dot(x0 + 62, yy, 4, g.ink); g.text((w < 460 ? "" : "says ") + (v.ok ? "stable, wrong" : "unstable"), x0 + 78, yy + 5, { color: v.ok ? g.phase(0.25) : g.ink, size: w < 460 ? 13 : 14 }); });
    }
    g.line([[0, split], [w, split]], g.faint, 1);
    const f = (s.f = g.frame(16, split + 12, w - 32, h - split - 46, [0, END], [ring ? -24 : -26, 2])), blur = ring ? -16.3 : Math.log10(BLUR), slope = (k) => (p) => Math.log10(ring ? 3 / 13 : GRID[s.which]) - k * p, yb = f.Y(blur);
    const fog = ctx.createLinearGradient(0, yb - 14, 0, yb + 30); fog.addColorStop(0, "rgba(150,140,190,0)"); fog.addColorStop(1, "rgba(150,140,190,.2)"); ctx.fillStyle = fog; ctx.fillRect(0, yb - 14, w, h - yb + 14);
    ctx.save(); ctx.beginPath(); ctx.rect(0, split, w, f.y + f.h - split + 6); ctx.clip(); ctx.setLineDash([5, 6]); if (!ring) g.plot(f, slope(1), 0, END, g.phase(0.25), 1.8); ctx.setLineDash([]); g.plot(f, slope(ring ? 1 : 0.5), 0, END, g.phase(0.75), 3); ctx.restore();
    g.text(ring ? "the blur" : "the blur (a sketch)", 14, Math.min(h - 40, yb + 24), { size: 13 });
    if (!ring) { g.text("measured", f.X(21), f.Y(slope(0.5)(21)) - 12, { color: g.phase(0.75), size: 15 }); g.text("the tidy guess", f.X(11.5) - 8, f.Y(slope(1)(11.5)) + 14, { color: g.phase(0.25), size: 15, align: "right" }); } else g.text("fades in a straight line", w - 16, f.Y(slope(1)(11)), { color: g.phase(0.75), size: 15, align: "right" });
    const x = f.X(s.p); g.dash([x, split + 4], [x, f.y + f.h], "rgba(243,236,223,.5)"); if (y > -26) { g.glow(x, f.Y(y), 26, 0.75, 1); g.dot(x, f.Y(y), 5, g.ink); } if (!ring) { const z = f.Y(slope(1)(s.p)); if (z < f.y + f.h) g.dot(x, z, 4, g.phase(0.25)); }
    g.text("Far from collapse", 14, h - 10, { size: 13 }); g.text("At the edge \u2192", w - 14, h - 10, { size: 13, align: "right" });
  },
  read: (s) => { const gap = gapOf(s), v = warning(s.which, gap); return s.which === "ring" ? [["True margin", sci(-v)], ["Orders that get it wrong", `${s.wrong} of 6`, s.wrong ? "wrong" : "still"]] : [["Distance left", sci(gap, 0)], ["Warning number", sci(v), v > BLUR ? "still" : "wrong"], ["Tidy guess", sci(GRID[s.which] * gap), GRID[s.which] * gap > BLUR ? "" : "wrong"]]; },
  say: (s) => { const gap = gapOf(s); if (s.which === "ring") return !s.wrong ? "This network is truly unstable, and all six ways of running the check say so. Move closer to the edge." : s.wrong < 6 ? `One table, one truth: unstable. Yet ${s.wrong} of the 6 row orders call it stable. Your browser just did these sums.` : "All six orders now agree, and all six are wrong. Only exact arithmetic still sees the instability.";
    return warning(s.which, gap) <= BLUR ? "Only here, absurdly close to collapse, does the warning sink into the blur and its sign become guesswork." : GRID[s.which] * gap <= BLUR ? "By the tidy guess the warning should already be lost in the blur. The real one fades far more gently, like a square root, and still reads clearly." : "The load creeps towards collapse and the warning number falls. The tidy guess falls twice as steeply on this scale."; },
};
