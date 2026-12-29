// Workers share jobs through one ticket counter. Moves: claim, finish, rest, and a new round once every
// job is done. With an indivisible claim no job is ever held twice. Broken: read, pause, write.
import { ease, TAU } from "./_g1.js";
export const begin = (T, W) => ({ T, next: 0, done: 0, round: 0, ws: Array.from({ length: W }, () => ["idle", -1]), taken: Array(T).fill(0), fin: Array(T).fill(false) });
// The one move worker i can make now, or null. Works in place.
export function move(q, i, broken = false) {
  const w = q.ws[i], [p, t] = w;
  if (p === "idle" && q.next < q.T) { if (broken) { w[0] = "read"; w[1] = q.next; } else { w[0] = "claimed"; w[1] = q.next++; q.taken[w[1]]++; } }
  else if (p === "read") { w[0] = "claimed"; q.next = t + 1; q.taken[t]++; }
  else if (p === "claimed") { w[0] = "completed"; q.done++; q.fin[t] = true; }
  else if (p === "completed") { w[0] = "idle"; w[1] = -1; }
  else return null;
  return w[0];
}
export const holding = (q) => q.ws.filter((w) => w[0] === "claimed").length;
export const canAdvance = (q) => q.next >= q.T && !q.ws.some((w) => w[0] === "claimed" || w[0] === "read");
export function advance(q) { q.next = q.done = 0; q.round++; q.ws.forEach((w) => { w[0] = "idle"; w[1] = -1; }); q.taken.fill(0); q.fin.fill(false); }
export const movesLeft = (q) => 3 * (q.T - q.next) + 2 * holding(q) + q.ws.filter((w) => w[0] === "completed").length;
const fresh = (s) => { s.q = begin(s.T, s.W); s.lag = Array(s.W).fill(0); s.wait = 0; s.doubles = 0; s.twice = 0; }, pulse = (s, i) => { const r = move(s.q, i, s.broken); if (r === "claimed" && s.q.taken[s.q.ws[i][1]] === 2) { s.doubles++; s.twice = 1; } s.lag[i] = 1; return r; };

export default {
  live: true,
  controls: [
    { id: "broken", type: "toggle", label: "Break the rule", value: false, act: fresh }, { id: "auto", type: "toggle", label: "Run by itself", value: true },
    { id: "W", label: "Workers", min: 1, max: 12, step: 1, value: 8, act: fresh }, { id: "T", label: "Jobs", min: 1, max: 30, step: 1, value: 24, act: fresh },
  ],
  init(s) { fresh(s); for (let k = 0; k < 30; k++) pulse(s, (k * 5 + (k >> 3)) % s.W); },
  draw(g, s) {
    const { w, h } = g, q = s.q, cx = w / 2, cy = h / 2, R = Math.min(w, h) / 2 - 24, r1 = R * 0.6, r0 = Math.max(44, R * 0.25), A = (i, n) => -Math.PI / 2 + (i * TAU) / n, at = (a, r) => [cx + r * Math.cos(a), cy + r * Math.sin(a)];
    if (s.auto) { s.wait -= g.dt; if (s.wait <= 0) { s.wait = 0.13; if (canAdvance(q)) { s.wait = 1.1; if (s.over) { advance(q); s.over = false; } else s.over = true; } else { s.over = false; const can = q.ws.flatMap((v, i) => (v[0] === "claimed" ? [i] : v[0] !== "idle" || q.next < q.T ? [i, i, i, i] : [])); pulse(s, can[Math.floor(Math.random() * can.length)]); } } }
    s.twice = Math.max(0, s.twice - g.dt * 0.8); s.lag = s.lag.map((v) => ease(v, 0, g.dt, 5)); s.spots = q.ws.map((_, i) => at(A(i, q.ws.length), r1));
    q.ws.forEach(([p, t], i) => { if (p !== "claimed") return; const hue = i / q.ws.length, a = s.spots[i], b = at(A(t, q.T), R); g.line([a, b], g.phase(hue, 0.22), 7); g.line([a, b], g.phase(hue), q.taken[t] > 1 ? 3.5 : 2); g.glow(...b, 30, hue, 0.9); }); // a beam to the job in hand
    // jobs on the rim
    const job = Math.min(13, (Math.PI * R) / q.T * 0.62); g.ring(cx, cy, R, "rgba(200,190,215,.12)", 1);
    q.taken.forEach((n, j) => { const [x, y] = at(A(j, q.T), R), who = q.ws.findIndex((v) => v[0] === "claimed" && v[1] === j); if (n > 1) { g.glow(x, y, 40 + 16 * Math.sin(g.t * 5), 0.25, 1); g.ring(x, y, job + 6, g.phase(0.25), 3); } g.dot(x, y, job, q.fin[j] ? "rgba(243,236,223,.92)" : g.ground); g.ring(x, y, job, n ? g.ink : g.dim, 1.4); g.text(String(j), x, y + 4.5, { size: Math.min(13, job + 1), mono: true, align: "center", color: q.fin[j] ? g.ground : n ? g.ink : g.dim }); });
    // the counter, with the moves left in this round drawn as an arc
    const left = movesLeft(q); g.dot(cx, cy, r0, "rgba(10,9,17,.82)"); g.ring(cx, cy, r0, g.faint, 1.5); if (!s.broken && left) { g.ctx.beginPath(); g.ctx.arc(cx, cy, r0, -Math.PI / 2, -Math.PI / 2 + (TAU * left) / (3 * q.T)); g.ctx.strokeStyle = g.ink; g.ctx.lineWidth = 3; g.ctx.stroke(); }
    g.text(q.next < q.T ? String(q.next) : "none", cx, cy + 6, { size: q.next < q.T ? Math.min(38, r0 * 0.8) : 19, mono: true, align: "center", color: g.ink }); g.text("next ticket", cx, cy + Math.min(26, r0 * 0.55), { size: 13, align: "center" });
    // workers and their tickets
    q.ws.forEach(([p, t], i) => { const [x, y] = s.spots[i], hue = i / q.ws.length, k = s.lag[i], a = A(i, q.ws.length), c = at(a, r0 + 4);
      if (p === "read") g.dash([x, y], c, g.phase(hue), 2); else if (p === "claimed" && k > 0.03) g.line([c, [x, y]], g.phase(hue, k), 3);
      const busy = p !== "idle"; g.glow(x, y, busy ? 34 + 14 * k : 14, hue, busy ? (p === "completed" ? 0.5 : 1) : 0.4); g.dot(x, y, 14, g.ground); g.ring(x, y, 14, g.phase(hue), 2.2); g.text(p === "idle" || p === "completed" ? "" : String(t), x, y + 5, { size: 14, mono: true, align: "center", color: g.ink }); if (p === "completed") g.line([[x - 5, y], [x - 1, y + 4], [x + 6, y - 5]], g.ink, 2); });
  },
  down(s) { let best = 30, k = -1; (s.spots || []).forEach(([x, y], i) => { const d = Math.hypot(x - s.pointer.x, y - s.pointer.y); if (d < best) { best = d; k = i; } }); if (k < 0) return; if (s.auto) s.set("auto", false); if (canAdvance(s.q)) advance(s.q); else pulse(s, k); },
  read(s) { const q = s.q, ok = q.done + holding(q) === q.next; return [["Tickets handed out", q.next], ["Done + in progress", `${q.done} + ${holding(q)} = ${q.done + holding(q)}`, ok ? "still" : "wrong"], ["Jobs grabbed twice", s.doubles, s.doubles ? "wrong" : "still"], ...(s.broken ? [] : [["Moves left this round", movesLeft(q) + 1]])]; },
  say: (s) => s.broken ? (s.doubles ? "Grabbing is now two moves: read the number, then write the next one. Two workers read before either wrote, so the same job was grabbed twice." : "Grabbing is now two moves: read, then write. It can run fine for a while. Tap two resting workers one after the other, then tap both again.") : !s.auto ? "Tap the workers in any order you like: grab, finish, rest. Try to make two of them hold the same job. It is proved that you cannot." : "Workers act in random order with nobody in charge. Taking a ticket is one indivisible move, so no two lines ever reach the same job.",
};
