// Writing a number in base β, one digit at a time. Each row holds the leftover on a ruler from 0 to β:
// count the whole units (that is the digit), then magnify what is left β times to make the next row.
import { still, label, ease, power } from "./_g3.js";
import { PHI } from "../math.js";

export const CERTIFIED = { 4: "10.220122021121110301000010110010", 7: "20.202112002100000030020121222100", 10: "100.010221222211211220011112102012" }; // base π, 30 exact places
export function digits(x, base, count) { // greedy digits: rows of {place, r, d, rest}; stops when nothing is left
  let K = 0; while (base ** (K + 1) <= x * (1 + 1e-12)) K++; const rows = []; let r = x / base ** K;
  for (let j = K; rows.length < count || j >= 0; j--) { let d = Math.floor(r + 1e-9); const rest = Math.max(0, r - d) < 1e-8 ? 0 : r - d; rows.push({ place: j, r, d, rest }); if (!rest && j <= 0) break; r = rest * base; }
  return rows;
}
export const written = (rows, ended) => { let t = ""; for (const { place, d } of rows) { t += d > 9 ? `(${d})` : d; if (place === 0 && !(ended && rows.at(-1).place === 0)) t += "."; } return ended ? t : t + "…"; };
const name = (b) => (Math.abs(b - Math.PI) < 1e-9 ? "π" : Math.abs(b - PHI) < 1e-9 ? "φ" : String(+b.toFixed(3))), again = (s) => { s.seen = still() ? 99 : 0; };
const go = (b) => (s) => { s.exact = b; s.set("b", b); again(s); };

export default {
  live: true,
  controls: [
    { type: "button", label: "Base ten", act: go(10) }, { type: "button", label: "Base φ", act: go(PHI) }, { type: "button", label: "Base π", act: go(Math.PI) },
    { id: "x", label: "The number to write", min: 1, max: 20, step: 1, value: 4, act: again },
    { id: "b", label: "The base", min: 1.5, max: 10, step: 0.01, value: Math.PI, fmt: (v) => v.toFixed(2), act: (s) => { s.exact = 0; again(s); } },
  ],
  init(s) { s.exact = Math.PI; s.seen = still() ? 99 : 3.5; },
  draw(g, s) {
    const { w, h, ctx } = g, wide = w > 540, b = s.exact || s.b, left = wide ? 92 : 80, x0 = left, W = w - left - (wide ? 24 : 14), n = Math.max(4, Math.min(12, Math.floor((h - 74) / 38))), D = digits(s.x, b, 22), rows = D.slice(0, n), step = (h - 74) / n, bar = step * 0.5, top = 22, X = (v) => x0 + (v / b) * W;
    s.D = D; s.ended = !D.at(-1).rest; if (!still()) s.seen = Math.min(60, s.seen + g.dt * 2.4); const nice = (d) => g.phase(0.02 + d * (b > 5 ? 0.085 : 0.24));
    rows.forEach((q, i) => {
      const a = g.clamp(s.seen - i); if (a <= 0) return; const y = top + i * step, full = Math.min(q.r, b);
      ctx.globalAlpha = a; ctx.fillStyle = "rgba(200,190,215,.07)"; ctx.fillRect(x0, y, W, bar);
      for (let k = 0; k < q.d; k++) { const u = X(k) + 1, v = X(k + 1) - 1; const G = ctx.createLinearGradient(0, y, 0, y + bar); G.addColorStop(0, nice(q.d)); G.addColorStop(1, g.phase(0.02 + q.d * (b > 5 ? 0.085 : 0.24), 0.5)); ctx.fillStyle = G; ctx.fillRect(u, y, Math.max(1, v - u) * ease(g.clamp(a * 2 - k / Math.max(1, q.d))), bar); } ctx.globalAlpha = a;
      for (let k = 1; k < b; k++) g.line([[X(k), y - 2], [X(k), y + bar + 2]], g.faint, 1); g.line([[x0, y - 2], [x0, y + bar + 2]], g.dim, 1); g.line([[x0 + W, y - 2], [x0 + W, y + bar + 2]], g.dim, 1);
      if (q.rest) { // the leftover, and the lens that magnifies it into the next row
        ctx.fillStyle = "rgba(243,236,223,.92)"; ctx.fillRect(X(q.d), y, Math.max(1.5, X(full) - X(q.d)), bar);
        if (i < n - 1) { const e = g.clamp(s.seen - i - 0.6), y1 = y + bar, y2 = g.lerp(y1, y + step, e), P = (v) => g.lerp(X(q.d + v / b), X(v), e), c = ctx.createLinearGradient(0, y1, 0, y + step); c.addColorStop(0, "rgba(243,236,223,.3)"); c.addColorStop(1, "rgba(243,236,223,.05)"); g.fill([[X(q.d), y1], [X(Math.min(b, q.r)), y1], [P(q.rest * b), y2], [P(0), y2]], c); g.line([[X(q.d), y1], [P(0), y2]], g.faint, 1); if (q.d + 1 <= b + 1e-9) g.line([[X(q.d + 1), y1], [P(b), y2]], g.faint, 1); }
      } else if (a >= 1 && q.place <= 0) { g.glow(X(q.d), y + bar / 2, 26, 0.75, 1); label(g, "nothing left", Math.min(X(q.d) + 14, x0 + W - 82), y + bar / 2 + 5, { size: 14, color: g.ink }); }
      const p = q.place, ty = y + bar / 2 + 5, nm = name(b); if (p === 0) g.text("ones", 12, ty, { size: 13 }); else if (p === 1) g.text(nm, 12, ty, { size: 13 }); else if (nm.length > 2) g.text(`place ${String(p).replace("-", "−")}`, 12, ty, { size: 13 }); else power(g, 12, ty + 2, nm, String(p).replace("-", "−"), { size: 14 });
      g.text(q.d, left - 12, y + bar / 2 + 7, { size: 20, mono: true, align: "right", color: g.ink }); ctx.globalAlpha = 1;
    });
    const all = Math.abs(b - Math.PI) < 1e-9 && CERTIFIED[s.x], len = Math.floor((w - 90) / 10), t = all ? all.slice(0, Math.min(all.length, len)) + "…" : written(D.slice(0, Math.min(D.length, len)), s.ended); label(g, `${s.x} = ${t}`, w / 2, h - 16, { size: wide ? 19 : 15, mono: true, align: "center", color: g.ink });
  },
  read: (s) => { const b = s.exact || s.b; return [["Base", name(b)], [`${s.x} is written`, written(s.D.slice(0, 9), s.ended && s.D.length <= 9)], ["Digits", s.ended ? `ends after ${s.D.length}` : b === Math.PI ? "never end" : "no end in 22", s.ended ? "still" : "moves"]]; },
  say(s) { const b = s.exact || s.b; if (b === Math.PI) return s.ended ? `Base π still has plain names for 1, 2 and 3. Raise the number to 4 and the trouble starts.` : `Counting in π makes π itself read 10, but ${s.x} becomes a name without end. Each white leftover is magnified π times, and it never lands cleanly.`;
    if (Math.abs(b - PHI) < 1e-9) return `Base φ is irrational too, yet ${s.x} ends cleanly: ${written(s.D, true)}. The leftovers run out exactly.`; if (b === 10) return "In base ten a whole number has nothing left over once you reach the ones place. The ladder stops there."; return s.ended ? "With this base the leftovers run out and the name ends." : "Each white leftover is stretched to fill the next row. With this base it has not run out after 22 digits."; },
};
