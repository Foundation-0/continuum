// Nested fraction traps for π, exact in BigInt: at level k,
// lo = 16·A(1/5,2k) − 4·A(1/239,2k+1), hi = 16·A(1/5,2k+1) − 4·A(1/239,2k), A(1/q,m) = Σ (−1)ʲ/((2j+1)q^(2j+1)).
import { still } from "./_g5.js";
function A(q, m) { let n = 0n, d = 1n; const Q = BigInt(q); for (let j = 0; j < m; j++) { const e = BigInt(2 * j + 1) * Q ** BigInt(2 * j + 1); n = n * e + (j % 2 ? -d : d); d *= e; } return [n, d]; }
const mix = ([a, b], [c, d]) => [16n * a * d - 4n * c * b, b * d];
export const trap = (k) => ({ lo: mix(A(5, 2 * k), A(239, 2 * k + 1)), hi: mix(A(5, 2 * k + 1), A(239, 2 * k)) });
export const DIGITS = 60, ONE = 10n ** BigInt(DIGITS), fixed = ([n, d]) => (n * ONE) / d;
export const LEVELS = 13;
export const known = (lo, hi) => { const a = String(lo).padStart(DIGITS + 1, "0"), b = String(hi).padStart(DIGITS + 1, "0"); if (lo < 0n) return ""; let i = 0; while (i < a.length && a[i] === b[i]) i++; return a.slice(0, i); };

const sup = (e) => [...e].map((c) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[c]).join("");
const num = (z) => Number(z) / 1e60;
export default {
  live: true, touch: "none",
  controls: [
    { type: "button", label: "Tighten the trap", act: (s) => s.set("k", Math.min(LEVELS - 1, Math.round(s.k) + 1)) }, { type: "button", label: "Back to the start", act: (s) => s.set("k", 0) },
    { id: "k", label: "Depth of the trap", min: 0, max: LEVELS - 1, step: 1, value: 1 },
  ],
  init(s) { s.T = Array.from({ length: LEVELS }, (_, k) => { const t = trap(k), lo = fixed(t.lo), hi = fixed(t.hi); return { lo, hi, known: known(lo, hi) }; }); s.P = (s.T[LEVELS - 1].lo + s.T[LEVELS - 1].hi) / 2n; for (const t of s.T) { t.a = num(t.lo - s.P); t.b = num(t.hi - s.P); t.w = t.b - t.a; t.c = (t.a + t.b) / 2; } s.fence = [[223n, 71n, "223/71"], [22n, 7n, "22/7"]].map(([n, d, t]) => [num((n * ONE) / d - s.P), t]); s.z = still() ? 1 : 0; },
  drag(s, g, dx) { s.z = g.clamp(s.z + dx / 160, 0, LEVELS - 1); const k = Math.round(s.z); if (k !== s.k) s.set("k", k); },
  draw(g, s) {
    const { w, h, ctx } = g, cy = h * 0.6, cx = w / 2;
    if (!s.pointer.down) { const d = s.k - s.z, v = Math.sign(d) * Math.min(Math.abs(d), g.dt * Math.max(0.55, Math.abs(d) * 1.6)); s.z = still() ? s.k : s.z + v; }
    const i = Math.min(LEVELS - 2, Math.floor(s.z)), f = s.z - i, p = s.T[i], q = s.T[i + 1], W = Math.exp(g.lerp(Math.log(p.w), Math.log(q.w), f)), off = p.c + ((q.c - p.c) * (p.w - W)) / (p.w - q.w), rad = Math.min(w * 0.31, h * 0.35), k = (2 * rad) / W, X = (v) => cx + (v - off) * k;
    for (let r = 2 ** (Math.ceil(Math.log2(3 / k)) ); r * k < w * 1.3; r *= 2) g.ring(X(0), cy, r * k, `rgba(200,190,215,${0.3 * g.clamp(1.3 - (r * k) / w) * g.clamp((r * k) / 40)})`, 1);
    g.glow(X(0), cy, 60, 0.75, 0.35);
    // Rings around π, each half the last, then a ruler for every power of ten in view.
    const n0 = Math.ceil(Math.log10(k / (w * 1.2))), n1 = Math.floor(Math.log10(k / 5));
    for (let n = n0; n <= n1; n++) { const gap = k / 10 ** n, al = g.clamp((gap - 5) / 60) * g.clamp((w * 1.6 - gap) / w, 0.15, 1); if (n < 0) continue; const U = 10n ** BigInt(DIGITS - n), here = s.P / U, off0 = num(here * U - s.P), first = Math.ceil((0 - X(off0)) / gap), last = Math.floor((w - X(off0)) / gap);
      if (last - first < 400) for (let j = first; j <= last; j++) { const x = X(off0 + j / 10 ** n), v = here + BigInt(j), ten = v % 10n === 0n; if (ten) continue; const L = 6 + 22 * al; g.line([[x, cy - L], [x, cy + L]], `rgba(243,236,223,${0.16 + 0.34 * al})`, 1);
        if (gap > 62) { const t = String(v).padStart(n + 1, "0"), full = n ? `${t.slice(0, t.length - n)}.${t.slice(-n)}` : t; g.text(full.length > 6 ? `…${full.slice(-3)}` : full, x, cy + L + 17, { size: 13, align: "center", mono: true, color: `rgba(179,171,185,${g.clamp((gap - 62) / 30)})` }); } } }
    g.line([[0, cy], [w, cy]], g.faint, 1);
    // The traps themselves: each is a pair of fences and the bubble between them.
    s.T.forEach((t, j) => { const a = X(t.a), b = X(t.b), r = (b - a) / 2, on = j <= Math.ceil(s.z - 0.02), al = g.clamp(1 - Math.abs(j - s.z) * 0.45, 0.12, 1); if (r < 1.5 || r > w * 6 || !on) return;
      if (j === Math.round(s.z) && r < h) { const q = ctx.createRadialGradient(cx, cy, 0, (a + b) / 2, cy, r); q.addColorStop(0, `rgba(243,236,223,${0.16 * g.clamp(2 - r / (h * 0.42))})`); q.addColorStop(1, "rgba(243,236,223,.02)"); ctx.beginPath(); ctx.arc((a + b) / 2, cy, r, 0, 7); ctx.fillStyle = q; ctx.fill(); }
      g.ring((a + b) / 2, cy, r, `rgba(243,236,223,${0.75 * al})`, 1.6);
      for (const [x, hue] of [[a, 0.55], [b, 0.02]]) if (x > -60 && x < w + 60) { ctx.save(); ctx.globalCompositeOperation = "lighter"; const G = ctx.createLinearGradient(0, cy - 90, 0, cy + 90); G.addColorStop(0, g.phase(hue, 0)); G.addColorStop(0.5, g.phase(hue, al)); G.addColorStop(1, g.phase(hue, 0)); ctx.fillStyle = G; ctx.fillRect(x - 1.5, cy - 90, 3, 180); ctx.restore(); g.glow(x, cy, 26, hue, al); } });
    for (const [v, t] of s.fence) { const x = X(v); if (x > 20 && x < w - 20 && k < 2e4 && k > w / 1.5) { g.line([[x, cy - 60], [x, cy + 60]], "rgba(243,236,223,.7)", 1.4); g.text(t, x, cy - 68, { size: 13, align: "center", color: g.ink }); } }
    const cur = s.T[Math.round(s.z)], a = X(cur.a), b = X(cur.b); g.text("Too small", Math.max(12, a - 10), cy + 84, { size: 14, align: a < 84 ? "left" : "right", color: g.phase(0.55) }); g.text("Too big", Math.min(w - 12, b + 10), cy + 84, { size: 14, align: b > w - 70 ? "right" : "left", color: g.phase(0.02) });
    // Digits: bright once both fences agree on them.
    const size = Math.max(15, Math.min(30, w / 24)), all = String(s.P), ok = cur.known.length; ctx.font = `500 ${size}px "JetBrains Mono", monospace`; const cw = ctx.measureText("0").width, per = Math.floor((w - 36) / cw), row = [..."3." + all.slice(1, 47)].slice(0, 2 * per);
    row.forEach((c, j) => { const lit = j === 0 ? ok > 0 : j === 1 ? ok > 1 : j - 1 < ok; g.text(lit ? c : j === 1 ? "." : "·", 18 + (j % per) * cw, 18 + size + Math.floor(j / per) * size * 1.35, { size, mono: true, weight: 500, color: lit ? g.ink : "rgba(200,190,215,.35)" }); });
    s.cur = cur;
  },
  read: (s) => [["Gap between the fractions", s.cur.w > 0.01 ? s.cur.w.toFixed(3) : s.cur.w.toExponential(2).replace(/e-(\d+)/, (_, e) => ` × 10⁻${sup(e)}`)], ["Digits pinned down", String(s.cur.known.length)]],
  say: (s) => { const k = Math.round(s.z); return k === 0 ? "Two fractions, one too small and one too big. π is somewhere in between, and that is all we claim to know. Tighten the trap." : k === 1 ? "The trap has shrunk about three thousand times. The two fractions already agree on 3.14." : k === 2 ? "Both sides are now tighter than the ancient fences 223/71 and 22/7, and five decimals are certain." : `The view is now ${(s.T[0].w / s.cur.w).toExponential(0).replace(/e\+(\d+)/, (_, e) => ` × 10${sup(e)}`)} times closer than at the start. Nobody ever holds all of π, only a trap as small as you ask for.`; },
};
