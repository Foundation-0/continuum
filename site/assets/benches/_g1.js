// Shared by this group of benches: a few vector helpers, seeded randomness, and a way to ask for one more frame.
export const TAU = 2 * Math.PI;
export const again = (s) => queueMicrotask(s.redraw); // keep easing without a permanent loop
export const ease = (a, b, dt, rate = 7) => (Math.abs(b - a) < 1e-3 ? b : a + (b - a) * (1 - Math.exp(-rate * dt)));
export const dot = (a, b) => { let t = 0; for (let i = 0; i < a.length; i++) t += a[i] * b[i]; return t; };
export function rng(seed) { let a = seed >>> 0; return () => { a = (a + 0x6d2b79f5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
export function arrow3(r) { const z = 2 * r() - 1, a = TAU * r(), q = Math.sqrt(1 - z * z); return [q * Math.cos(a), z, q * Math.sin(a)]; }
const ONES = "zero one two three four five six seven eight nine ten eleven twelve thirteen fourteen fifteen sixteen seventeen eighteen nineteen".split(" "), TENS = ["", "", "twenty", "thirty", "forty", "fifty", "sixty"];
export const word = (n) => (n < 20 ? ONES[n] : n < 70 ? TENS[Math.floor(n / 10)] + (n % 10 ? "-" + ONES[n % 10] : "") : String(n));
export const cap = (t) => t[0].toUpperCase() + t.slice(1);
export function halo(g, t, x, y, o = {}) { const c = g.ctx; c.save(); c.shadowColor = g.ground; c.shadowBlur = 5; for (let i = 0; i < 4; i++) g.text(t, x, y, o); c.restore(); g.text(t, x, y, o); } // legible over lines
export function box(g, x, y, w, h, r, fill, stroke, width = 1.5) { const c = g.ctx; c.beginPath(); c.roundRect(x, y, w, h, r); if (fill) { c.fillStyle = fill; c.fill(); } if (stroke) { c.strokeStyle = stroke; c.lineWidth = width; c.stroke(); } }
