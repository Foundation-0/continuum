// Two costs: the school method 2n², and a cleverer one T(n) = 3T(⌈n/2⌉) + 4n with T(1) = 2.
// Each vertical light is one input size, up when the clever method loses and down when it wins.
import { still, label, ease, power } from "./_g3.js";

const memo = new Map([[1, 2]]);
export function T(n) { if (!memo.has(n)) memo.set(n, 3 * T(Math.ceil(n / 2)) + 4 * n); return memo.get(n); }
export const wins = (n) => T(n) < 2 * n * n;
export function verdict(limit) { if (!wins(limit)) return 0; let m = limit; while (m > 1 && wins(m - 1)) m--; return m; } // wins from here on, judging only by sizes up to `limit`
export const MARKS = [[36, "practical limit", ["2", "36"]], [79, "a famous sorting network", ["2", "79"]], [266, "stated physical ceiling", ["2", "266"]], [64 * Math.log2(590), "one case in the study", ["590", "64", " + 1"]]];
const LO = 40, HI = 420, sweep = (from, to) => (s) => { s.set("far", 0); s.set("n", from); s.go = to; };

export default {
  live: true,
  controls: [
    { id: "n", label: "Largest size you have tested", min: 60, max: HI, step: 1, value: 256, act: (s) => { s.go = 0; s.set("far", 0); } },
    { type: "button", label: "Stop at 256", act: sweep(90, 256) }, { type: "button", label: "Keep testing", act: (s) => { s.set("far", 0); s.go = HI; } },
    { type: "choice", id: "far", label: "Scale", value: 0, options: [[0, "Close up"], [1, "Zoom out"]] },
  ],
  init(s) { s.zoom = 0; s.shown = 256; s.go = 0; },
  down(s, g) { this.drag(s, g); },
  drag(s, g) { if (s.far) return; const f = s.f; s.go = 0; s.set("n", Math.round(g.clamp(LO + ((s.pointer.x - f.x) / f.w) * (HI - LO), 60, HI))); },
  draw(g, s) {
    const { w, h, ctx } = g, wide = w > 540, x0 = 16, W = w - 32, mid = h * 0.52, A = Math.min(h * 0.3, 170); s.f = { x: x0, w: W };
    if (s.go) { const slow = s.n >= 250 && s.n < 285 ? 9 : 46; s.acc = (s.acc || 0) + g.dt * slow; const d = Math.floor(s.acc); if (d || still()) { s.acc -= d; const v = still() ? s.go : Math.min(s.go, s.n + d); if (v >= s.go) s.go = 0; s.n = v; queueMicrotask(() => s.set("n", v)); } }
    s.zoom += (s.far - s.zoom) * (still() ? 1 : Math.min(1, g.dt * 4)); if (Math.abs(s.far - s.zoom) < 0.003) s.zoom = s.far; const near = g.clamp(1 - s.zoom * 1.7), wideOut = ease(g.clamp(s.zoom * 1.7 - 0.7));
    if (near > 0) { ctx.save(); ctx.globalAlpha = near; const X = (n) => x0 + ((n - LO) / (HI - LO)) * W, bw = W / (HI - LO), v = verdict(s.n), Y = (r) => mid - Math.sign(r) * A * Math.min(1, Math.abs(r)) ** 0.8;
      for (let n = LO; n <= s.n; n++) { const r = T(n) / (2 * n * n) - 1, lose = r >= 0, y = Y(r), k = v && n >= v ? 1 : 0.62; const q = ctx.createLinearGradient(0, mid, 0, y); q.addColorStop(0, g.phase(lose ? 0 : 0.75, 0.06)); q.addColorStop(1, g.phase(lose ? 0 : 0.75, k)); ctx.fillStyle = q; ctx.fillRect(X(n) - bw * 0.42, Math.min(mid, y), Math.max(0.8, bw * 0.84), Math.abs(y - mid)); ctx.fillStyle = g.phase(lose ? 0 : 0.75, k); ctx.fillRect(X(n) - bw * 0.42, y - (lose ? 1.5 : 0), Math.max(0.8, bw * 0.84), 1.8); }
      g.line([[x0, mid], [X(s.n), mid]], g.ink, 1.2); const xe = X(s.n), fog = ctx.createLinearGradient(xe, 0, Math.min(w, xe + 70), 0); fog.addColorStop(0, "rgba(120,110,140,.22)"); fog.addColorStop(1, "rgba(120,110,140,.05)"); ctx.fillStyle = fog; ctx.fillRect(xe, mid - A * 1.15, x0 + W - xe, A * 2.3);
      g.line([[xe, mid - A * 1.2], [xe, mid + A * 1.2]], g.ink, 2); g.dot(xe, mid, 6, g.ink); label(g, String(s.n), g.clamp(xe, 34, w - 34), mid + A * 1.2 + 20, { size: 16, mono: true, align: "center", color: g.ink });
      if (x0 + W - xe > 92) g.text("not tested", xe + 14, mid + 5, { size: 14 }); g.text("clever method loses", x0, mid - A - 14, { size: 14, color: g.phase(0) }); g.text("clever method wins", x0, mid + A + 6, { size: 14, color: g.phase(0.75) });
      if (v > LO) { g.line([[X(v), mid], [X(v), mid + A * 0.98]], g.ink, 1.2); if (X(v) > 150) label(g, String(v), X(v) - 6, mid + 20, { size: 15, mono: true, align: "right", color: g.ink }); }
      label(g, v ? `Verdict: wins from ${v} on` : "Verdict: no win yet", w / 2, 30, { size: wide ? 21 : 18, align: "center", color: g.ink }); ctx.restore(); }
    if (wideOut > 0) { // one tick per doubling
      ctx.save(); ctx.globalAlpha = wideOut; const top = 620, X = (b) => x0 + (b / top) * W * wideOut, y = h * 0.6; for (let b = 0; b <= top; b += wide ? 2 : 4) { const big = b % 100 === 0; ctx.fillStyle = b <= 36 ? g.phase(0.75, 0.9) : b <= 266 ? "rgba(243,236,223,.5)" : g.phase(0, 0.42); ctx.fillRect(X(b), y - (big ? 14 : 7), 1, big ? 28 : 14); }
      g.glow(X(Math.log2(280)), y, 24, 0.75, 1); const sl = X(266), q = ctx.createLinearGradient(sl, 0, w, 0); q.addColorStop(0, g.phase(0, 0.16)); q.addColorStop(1, g.phase(0, 0.02)); ctx.fillStyle = q; ctx.fillRect(sl, h * 0.28, w - sl, y - h * 0.28);
      const rowY = [0.09, 0.2, 0.31, 0.43]; MARKS.forEach(([b, t, v], i) => { const x = X(b), yy = h * rowY[i], hue = b > 266 ? 0 : b > 40 ? 0.25 : 0.75, right = x > w * 0.6; g.line([[x, y], [x, yy]], b === 266 ? g.ink : g.phase(hue, 0.8), b === 266 ? 2 : 1.3); g.glow(x, y, 20, hue, 0.9); const o = { align: right ? "right" : "left" }, dx = right ? -8 : 8; label(g, t, x + dx, yy + 12, { size: 14, color: g.ink, ...o }); power(g, x + dx, yy + 33, v[0], v[1], { tail: v[2], ...o }); });
      label(g, "280, from the close-up", X(8) + 2, y + 42, { size: 14, color: g.ink }); g.text("Every tick is another doubling of the input size.", w / 2, h * 0.8, { size: 14, align: "center" }); g.text("Beyond the ceiling, winning is only a theory.", w / 2, h * 0.8 + 22, { size: 14, align: "center" }); ctx.restore(); }
  },
  read: (s) => { const v = verdict(s.n); return [["Sizes tested", `1 to ${s.n}`], ["School method", (2 * s.n * s.n).toLocaleString("en")], ["Clever method", T(s.n).toLocaleString("en"), wins(s.n) ? "still" : "moves"], ["Seems to win from", v || "nowhere yet", v >= 280 ? "still" : v ? "wrong" : ""]]; },
  say(s) { if (s.far) return "Zoomed out, the whole close-up is one speck on the left. Some methods only start to win past the study's stated physical ceiling, so if that ceiling holds they never pay off in practice."; const v = verdict(s.n);
    if (s.n >= 280) return "Now the verdict is right. From 280 on the clever method wins at every size, for good."; if (s.n > 256) return `At 257 the clever method suddenly loses again, and it keeps losing through 279. The verdict you had at 256 was wrong.`;
    return v ? `If you stopped testing here you would announce a win from ${v} on.${s.n === 256 ? " Drag the line one step further." : " Keep going."}` : "At this size the clever method still costs more. Drag the line to test further."; },
};
