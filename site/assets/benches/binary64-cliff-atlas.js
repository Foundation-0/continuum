// Every dot is a table [[a,0,b],[0,a,b],[b,b,C/D]]. It is stable exactly when the whole number
// N = a·C − 2·b²·D is positive (BigInt). The browser's own doubles answer too: the last Cholesky pivot.
import { cholesky, minus, sci } from "./_g4.js";
export const exactN = (a, b, C, D) => BigInt(a) * BigInt(C) - 2n * BigInt(b) * BigInt(b) * BigInt(D);
export const lastPivot = (a, b, C, D) => cholesky([[a, 0, b], [0, a, b], [b, b, Number(C) / D]]).last;
const B0 = 924, B1 = 1124, DEEP = 4n;
export function field(a, bits) {
  const D = 2 ** bits, out = [];
  for (let b = B0; b <= B1; b++) {
    const base = (2n * BigInt(b * b) * BigInt(D)) / BigInt(a);
    for (let k = -DEEP; k <= DEEP; k++) {
      const C = base + k; if (C > 9007199254740992n) continue; // beyond this a double would round the input itself
      const N = exactN(a, b, C, D), pivot = lastPivot(a, b, C, D);
      if (Math.abs(Number(N) / a) < 4) out.push({ a, b, C, D, N, pivot, y: Number(N) / a, lie: N !== 0n && pivot > 0 !== N > 0n });
    }
  }
  return out;
}
const refresh = (s) => { s.dots = field(s.a, s.bits); s.lies = s.dots.filter((d) => d.lie); s.pick = s.lies.find((d) => d.b === 1024) || s.lies.reduce((m, d) => (!m || Math.abs(d.b - 1024) < Math.abs(m.b - 1024) ? d : m), null) || s.dots.reduce((m, d) => (Math.abs(d.b - 1024) + Math.abs(d.y) * 9 < Math.abs(m.b - 1024) + Math.abs(m.y) * 9 ? d : m)); };
const go = (a, bits) => (s) => { s.set("a", a); s.set("bits", bits); refresh(s); };
const word = (x) => (x > 0 ? "stable" : "unstable");

export default {
  controls: [
    { type: "button", label: "Falsely stable", act: go(19, 33) }, { type: "button", label: "False alarm", act: go(3, 32) },
    { id: "a", label: "First entry of the table, a", min: 3, max: 43, step: 1, value: 19, act: refresh },
    { id: "bits", label: "Size of the numbers", min: 28, max: 33, step: 1, value: 33, fmt: (v) => `${(2 * 1024 * 1024 * 2 ** v).toFixed(0).length} digits`, act: refresh },
  ],
  init: refresh,
  down(s, g) {
    const f = s.f, { x, y } = s.pointer; if (!f || y > f.y + f.h + 14) return;
    let best = null, m = 1e9; for (const d of s.dots) { const q = Math.hypot(f.X(d.b) - x, f.Y(d.y) - y) - (d.lie ? 14 : 0); if (q < m) { m = q; best = d; } } s.pick = best;
  },
  draw(g, s) {
    const { w, h } = g, foot = 128, f = (s.f = g.frame(14, 16, w - 28, h - foot - 38, [B0 - 1, B1 + 1], [-4.6, 4.6])), sea = f.Y(0), r = Math.max(1.1, Math.min(2.2, w / 340));
    const q = g.ctx.createLinearGradient(0, sea - 60, 0, sea + 60); q.addColorStop(0, "rgba(243,236,223,0)"); q.addColorStop(0.5, "rgba(243,236,223,.13)"); q.addColorStop(1, "rgba(243,236,223,0)");
    g.ctx.fillStyle = q; g.ctx.fillRect(0, sea - 60, w, 120); g.line([[0, sea], [w, sea]], "rgba(243,236,223,.75)", 1);
    for (const d of s.dots) if (!d.lie) { const near = 1 - Math.min(1, Math.abs(d.y) / 5); g.dot(f.X(d.b), f.Y(d.y), r * (0.7 + 0.5 * near), d.N === 0n ? g.ink : g.phase(d.N > 0n ? 0.75 : 0, 0.3 + 0.6 * near)); }
    for (const d of s.lies) { const x = f.X(d.b), y = f.Y(d.y); g.glow(x, y, 20, 0.25, 0.95); g.dot(x, y, r * 1.5, g.ink); }
    const tag = (t, y) => { g.ctx.font = '14px "Source Serif 4", serif'; const W = g.ctx.measureText(t).width; g.ctx.fillStyle = "rgba(13,11,21,.82)"; g.ctx.fillRect(14, y - 15, W + 12, 21); g.text(t, 20, y, { color: g.ink }); };
    tag("Truly stable", f.y + 15); tag("Truly unstable", f.y + f.h - 6);
    const p = s.pick, x = f.X(p.b), y = f.Y(p.y); g.ring(x, y, 11, g.ink, 1.5);
    const A = String(BigInt(p.a) * p.C), B = String(2n * BigInt(p.b * p.b) * BigInt(p.D)), top = h - foot, left = Math.max(16, w / 2 - 250), right = Math.min(w - 16, w / 2 + 250);
    g.line([[x, y + 11], [x, top - 14], [left, top - 14], [right, top - 14]], g.faint, 1);
    let same = 0; while (same < A.length && A.length === B.length && A[same] === B[same]) same++;
    const digits = (t, yy) => { g.ctx.font = '500 14px "JetBrains Mono", monospace'; const cw = g.ctx.measureText("0").width; [...t].forEach((c, i) => g.text(c, right - (t.length - i) * cw, yy, { mono: true, weight: 500, color: i < same ? g.dim : g.phase(0.25) })); };
    g.text(`a × C, a = ${p.a}`, left, top + 8); digits(A, top + 8); g.text(`2 × b² × D, b = ${p.b}`, left, top + 32); digits(B, top + 32);
    g.text("Exact", left, top + 64, { color: g.ink, size: 15 }); g.text(`${minus(p.N > 0n ? "+" + p.N : p.N)}, ${p.N === 0n ? "on the edge" : word(Number(p.N))}`, right, top + 64, { align: "right", mono: true, color: g.ink });
    g.text("This browser", left, top + 90, { color: g.ink, size: 15 }); g.text(`${p.pivot > 0 ? "+" : ""}${sci(p.pivot)}, ${word(p.pivot)}`, right, top + 90, { align: "right", mono: true, color: p.lie ? g.phase(0.25) : g.ink });
  },
  read: (s) => [["Tables on show", s.dots.length], ["Wrong answers from this browser", s.lies.length, s.lies.length ? "wrong" : "still"], ["Largest margin it missed", s.lies.length ? `${s.lies.reduce((m, d) => Math.max(m, Math.abs(Number(d.N))), 0)} in ${String(2n ** 21n * BigInt(2 ** s.bits)).length} digits` : "none"]],
  say: (s) => { const p = s.pick; return !s.lies.length ? "Each dot is a table of numbers, stored perfectly. At this size the browser gets every one right. Make the numbers bigger."
    : p.lie ? `The circled table is ${word(Number(p.N))}, by a margin of ${p.N > 0n ? p.N : -p.N} in ${String(2n * BigInt(p.b * p.b) * BigInt(p.D)).length} digits. Your browser just worked it out and said ${word(p.pivot)}.`
    : p.N === 0n ? "The circled table sits exactly on the edge. Tap a pink light to see one your browser gets wrong." : `Your browser gets the circled table right. The ${s.lies.length} pink lights are tables it calls wrongly. Tap one.`; },
};
