// A chemical switch: dx/dt = −(x−1)(x−2)(x−2−ε), drawn as a marble on the landscape whose slope is that speed.
// Resting points are counted twice: exactly with whole numbers, and with a Sturm chain in ordinary doubles.
import { minus, still } from "./_g4.js";
export const cubic = (N) => [N, -(5n * N + 1n), 8n * N + 3n, -(4n * N + 2n)]; // N = 1/ε, roots 1, 2, 2+ε
export const disc = ([a, b, c, d], k = (n) => BigInt(n)) => k(18) * a * b * c * d - k(4) * b * b * b * d + b * b * c * c - k(4) * a * c * c * c - k(27) * a * a * d * d;
// Positive discriminant means three separate real roots; alternating signs mean none of them is negative.
export const exactCount = (N) => { const p = cubic(N); return disc(p) > 0n && p.every((v, i) => (i % 2 ? v < 0n : v > 0n)) ? 3 : NaN; };
export function floatCount(N) {
  const p = cubic(BigInt(N)).map(Number), chain = [p, [3 * p[0], 2 * p[1], p[2]]];
  const rest = (A, B) => { A = [...A]; while (A.length >= B.length) { const q = A[0] / B[0]; for (let i = 0; i < B.length; i++) A[i] -= q * B[i]; A.shift(); } while (A.length && A[0] === 0) A.shift(); return A; };
  for (;;) { const r = rest(chain.at(-2), chain.at(-1)); if (!r.length) break; chain.push(r.map((x) => -x)); if (r.length === 1) break; }
  const flips = (v) => { v = v.filter((x) => x); return v.reduce((t, x, i) => t + (i && x > 0 !== v[i - 1] > 0 ? 1 : 0), 0); };
  return flips(chain.map((q) => q.at(-1))) - flips(chain.map((q) => q[0]));
}
const V = (y, e) => y ** 4 / 4 + ((1 - e) * y ** 3) / 3 - (e * y * y) / 2; // height, with y = x − 2
const count = (s) => { s.N = 10 ** s.p; s.e = 1 / s.N; s.exact = exactCount(BigInt(s.N)); s.float = floatCount(s.N); };

export default {
  live: true,
  controls: [
    { id: "p", label: "Distance between the two right-hand resting points", min: 0, max: 8, step: 1, value: 2, fmt: (v) => (v ? `1/${(10 ** v).toLocaleString("en")}` : "1"), act: (s) => { count(s); s.y = 0.75; } },
    { type: "button", label: "Drop it on the right", act: (s) => { s.y = 1.1; } }, { type: "button", label: "Drop it on the left", act: (s) => { s.y = -0.35; } },
  ],
  init(s) { s.y = 1; count(s); },
  drag(s, g) { s.y = g.clamp(s.f.invX(s.pointer.x) - 2, -1.6, 1.45); s.held = true; }, down(s, g) { this.drag(s, g); }, up(s) { s.held = false; },
  draw(g, s) {
    const { w, h } = g, foot = 92, e = s.e, f = (s.f = g.frame(0, h * 0.34, w, h - foot - h * 0.34 - 14, [0.42, 3.5], [V(-1, e) - 0.03, V(-1, e) + 0.62])), Yv = (y) => Math.max(-20, f.Y(V(y, e)));
    if (!s.held) for (let i = 0; i < (still() ? 1500 : 8); i++) { const slow = Math.min(1, Math.max(Math.abs(s.y), e)); s.y -= ((s.y + 1) * s.y * (s.y - e) * g.dt * 0.5) / slow; } // the clock runs faster where the ground is flat
    const ground = []; for (let i = 0; i <= 260; i++) { const x = 0.42 + (3.08 * i) / 260; ground.push([f.X(x), Yv(x - 2)]); }
    const q = g.ctx.createLinearGradient(0, f.y, 0, f.y + f.h + 20); q.addColorStop(0, "rgba(190,175,220,.12)"); q.addColorStop(1, "rgba(190,175,220,.03)"); g.fill([...ground, [w, f.y + f.h + 14], [0, f.y + f.h + 14]], q); g.line(ground, g.ink, 2);
    for (const [y, hue] of [[-1, 0.75], [0, 0], [e, 0.75]]) { const X = f.X(2 + y), Y = Yv(y); g.dash([X, Y + 6], [X, f.y + f.h - 8], g.phase(hue, 0.6)); g.glow(X, Y, 16, hue, 0.6); }
    g.text("1", f.X(1), f.y + f.h + 10, { align: "center", color: g.ink, size: 15 }); g.text(s.p ? "2 and a bit more" : "2", f.X(2), f.y + f.h + 10, { align: "center", color: g.ink, size: 15 }); if (!s.p) g.text("3", f.X(3), f.y + f.h + 10, { align: "center", color: g.ink, size: 15 });
    const my = Yv(s.y); g.glow(f.X(2 + s.y), my - 9, 34, 0.12, 0.9); g.dot(f.X(2 + s.y), my - 9, 9, g.ink);
    if (s.p) { // a loupe that magnifies by 1/ε: the little valley never changes shape
      const r = Math.min(h * 0.17, w * 0.2, 92), cx = f.X(2), cy = r + 10, k = r / 1.45, Lx = (u) => cx + (u - 0.5) * k, Lh = (u) => u ** 3 / 3 - u * u / 2 + (e * u ** 4) / 4 - (e * u ** 3) / 3, Ly = (u) => cy + r * 0.12 - Lh(u) * k * 2.6;
      g.line([[cx - r * 0.96, cy + r * 0.28], [f.X(2), Yv(0) - 2], [cx + r * 0.96, cy + r * 0.28]], g.faint, 1); g.dot(cx, cy, r, "rgba(16,13,26,.96)"); g.ctx.save(); g.ctx.beginPath(); g.ctx.arc(cx, cy, r, 0, 7); g.ctx.clip();
      const c = []; for (let u = -1.2; u <= 2.2; u += 0.04) c.push([Lx(u), Ly(u)]); g.fill([...c, [cx + r, cy + r], [cx - r, cy + r]], "rgba(190,175,220,.14)"); g.line(c, g.ink, 2);
      g.glow(Lx(0), Ly(0), 18, 0, 0.8); g.glow(Lx(1), Ly(1), 18, 0.75, 0.8); const u = s.y / e; if (Math.abs(u) < 4) { g.glow(Lx(u), Ly(u) - 8, 24, 0.12, 0.8); g.dot(Lx(u), Ly(u) - 8, 7, g.ink); } g.ctx.restore(); g.ring(cx, cy, r, g.ink, 1.5);
      const side = w > 560; g.text(`Magnified ${s.N.toLocaleString("en")}×`, side ? cx + r + 14 : 12, side ? cy : 2 * r + 34, { size: 13 });
    }
    const row = (y, name, n, bad) => { g.text(name, 14, y, { color: g.ink, size: 15 }); for (let i = 0; i < 3; i++) { const x = w - 150 + i * 26; if (i < n) { g.glow(x, y - 5, 17, bad ? 0.25 : 0.75, 0.9); g.dot(x, y - 5, 5, g.ink); } else g.ring(x, y - 5, 5, g.dim, 1); } g.text(`${n} found`, w - 12, y, { align: "right", color: bad ? g.phase(0.25) : g.ink }); };
    g.line([[0, h - foot + 14], [w, h - foot + 14]], g.faint, 1); row(h - 48, w < 400 ? "Whole numbers" : "Counting with whole numbers", s.exact, false); row(h - 16, w < 400 ? "Decimals" : "Counting with this browser's decimals", s.float, s.float !== 3);
  },
  read: (s) => [["Exact separating number", disc(cubic(BigInt(s.N))).toLocaleString("en"), "still"], ["Same formula in decimals", minus(disc(cubic(BigInt(s.N)).map(Number), Number).toLocaleString("en")), s.p === 8 ? "wrong" : ""]],
  say: (s) => { const where = s.held ? "" : Math.abs(s.y + 1) < 0.02 ? "The marble rests at 1, one position of the switch. " : Math.abs(s.y - s.e) < s.e * 0.1 ? `The marble rests in the right-hand position${s.p > 1 ? ", a valley too small to see without the lens" : ""}. ` : "";
    return s.float !== 3 ? `${where}The two resting points are now so close that this decimal method merges them and misses the switch. Whole numbers still find all three.` : `${where}${s.p ? "Shrink the gap further. In the lens the right-hand valley keeps its shape, but decimals will lose it." : "Drag the marble over the ridge at 2 and let go: it falls into the other valley."}`; },
};
