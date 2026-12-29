// The table [[1+δ,1-δ,0],[1-δ,1+δ,0],[0,0,1/100]] with δ = 2⁻ᵏ has determinant exactly 1/(25·2ᵏ). Exact fractions use
// BigInt; the stored numbers are real 64-bit doubles, whose neighbours near 1 sit 2⁻⁵² above and 2⁻⁵³ below.
import { glide } from "./_g2.js";
const gcd = (a, b) => (b ? gcd(b, a % b) : a < 0n ? -a : a), ratio = (n, d) => { const q = gcd(n, d); return [n / q, d / q]; };
export const exactDet = (k) => ratio(4n, 100n * 2n ** BigInt(k));
export const stored = (k) => [1 + 2 ** -k, 1 - 2 ** -k];
// Perfect arithmetic on the stored entries: every double here is a whole number of 2⁻⁵³ units.
export function storedDet(k) { const [u, v] = stored(k).map((x) => BigInt(x * 2 ** 53)); return ratio(u * u - v * v, 100n * 2n ** 106n); }
export const verdict = ([n]) => (n > 0n ? "positive" : n < 0n ? "not positive" : "no verdict");
const show = ([n, d]) => (n ? `${n}/${d}` : "0"), HUES = [0.02, 0.5];

export default {
  live: true,
  controls: [{ id: "k", label: "Sliver is 2 to the power", min: 46, max: 60, step: 1, value: 54, fmt: (v) => `−${v}` }, { type: "button", label: "Still visible", act: (s) => s.set("k", 51) }, { type: "button", label: "Half lost", act: (s) => s.set("k", 53) }, { type: "button", label: "Gone", act: (s) => s.set("k", 54) }],
  init(s) { s.z = 50.4; s.acc = 0; s.at = null; },
  drag(s, g, dx) { s.acc += dx / 32; const n = Math.trunc(s.acc); if (n) { s.acc -= n; s.set("k", g.clamp(s.k + n, 46, 60)); } },
  draw(g, s) {
    const { w, h, ctx } = g, wide = w > 560, cx = w / 2, top = h * 0.2, mid = h * 0.56, W = w / 2; s.z = glide(s.z, s.k, g.dt, 1.7); const px = (u) => cx + (u * 2 ** s.z * W) / 4.7, unit = px(2 ** -53) - cx;
    // storage slots: vertical posts where a double exists
    const post = (x, near) => { const q = ctx.createLinearGradient(0, mid - h * 0.16, 0, mid + 14); q.addColorStop(0, "rgba(41,204,189,0)"); q.addColorStop(1, near ? "rgba(41,204,189,1)" : "rgba(41,204,189,.9)"); g.line([[x, mid - h * 0.16], [x, mid + 12]], q, near ? 2.6 : 2); };
    const side = (sgn, step) => { if (step < 4) { const q = ctx.createLinearGradient(0, mid - h * 0.16, 0, mid + 14); q.addColorStop(0, "rgba(41,204,189,0)"); q.addColorStop(1, "rgba(41,204,189,.4)"); ctx.fillStyle = q; ctx.fillRect(sgn > 0 ? cx : 0, mid - h * 0.16, cx, h * 0.16 + 12); for (let x = 0; x < cx; x += Math.max(2, step)) g.line([[cx + sgn * x, mid - 10], [cx + sgn * x, mid + 12]], "rgba(41,204,189,.35)", 0.6); } else for (let x = step; x < cx; x += step) post(cx + sgn * x, false); };
    side(1, unit * 2); side(-1, unit); post(cx, true); g.line([[0, mid + 12], [w, mid + 12]], g.phase(0.75, 0.5), 1); g.line([[0, top], [w, top]], g.dim, 1.2); g.line([[cx, top - 7], [cx, top + 7]], g.ink, 1.5);
    g.text("the true numbers", 12, 22, { color: g.ink }); g.text("what a computer can store", wide ? 12 : cx, mid + 32, { color: g.ink, align: wide ? "left" : "center" }); g.text("1", cx, top - 14, { align: "center", color: g.ink, size: 16 }); if (wide) g.text("1", cx, mid + 34, { align: "center", color: g.ink, size: 16 });
    const real = [2 ** -s.k, -(2 ** -s.k)], kept = stored(s.k).map((x) => x - 1), want = kept.map((x) => x * 2 ** s.k); s.at = (s.at || real.map((x) => x * 2 ** s.k)).map((x, i) => glide(x, want[i], g.dt, 5)); // position in slivers
    real.forEach((r, i) => { const x0 = px(r), x1 = px(s.at[i] * 2 ** -s.k), curve = Array.from({ length: 25 }, (_, j) => { const u = j / 24, e = u * u * (3 - 2 * u); return [g.lerp(x0, x1, e), g.lerp(top, mid, u)]; }); g.line(curve, g.phase(HUES[i], 0.55), 1.6);
      for (let j = 0; j < 3; j++) { const u = (g.t * 0.45 + j / 3) % 1, e = u * u * (3 - 2 * u); g.glow(g.lerp(x0, x1, e), g.lerp(top, mid, u), 9, HUES[i], 0.8); }
      g.glow(x0, top, 34, HUES[i], 1); g.dot(x0, top, 5.5, g.ink); g.text(i ? "1 − sliver" : "1 + sliver", x0, top + (wide ? 30 : 28), { align: i ? "right" : "left", color: g.phase(HUES[i]) }); });
    const fused = Math.abs(kept[0] - kept[1]) < 1e-30, xs = s.at.map((u) => px(u * 2 ** -s.k)); xs.forEach((x, i) => { g.glow(x, mid, 40, HUES[i], 1); g.dot(x, mid, 6, g.ink); }); if (fused) { const r = 14 + 10 * ((g.t * 0.8) % 1); g.ring(cx, mid, r, `rgba(243,236,223,${1.2 - r / 24})`, 1.5); }
    // two verdict lamps
    const y = h * 0.84, E = exactDet(s.k), D = storedDet(s.k); [["True table", E, w * 0.26], ["Stored table", D, w * 0.74]].forEach(([t, d, x]) => { const ok = d[0] > 0n, R = Math.min(26, h * 0.055); g.text(t, x, y - R - 10, { align: "center" }); if (ok) g.glow(x, y, R * 2.4, 0.02, 0.9); g.ring(x, y, R, ok ? g.phase(0.02) : g.dim, 2); if (ok) g.line([[x - R * 0.4, y], [x - R * 0.08, y + R * 0.32], [x + R * 0.45, y - R * 0.34]], g.ink, 2.6); else g.line([[x - R * 0.42, y], [x + R * 0.42, y]], g.dim, 2.6); g.text(verdict(d), x, y + R + 22, { align: "center", color: g.ink, size: 16 }); });
  },
  read: (s) => [["True determinant", show(exactDet(s.k)), "moves"], ["Determinant after storing", show(storedDet(s.k)), storedDet(s.k)[0] ? "moves" : "still"]],
  say: (s) => s.k >= 54 ? "Both numbers were pushed onto the same slot, plain 1. The true table is healthy, but the stored one has lost the evidence, so the test declines to answer." : s.k === 53 ? "One number still has a slot of its own, the other has been rounded to 1. The verdict survives, but the determinant is already half gone." : "The sliver is wide enough for both numbers to find their own storage slots, so both tables give the same verdict. Make it thinner.",
};
