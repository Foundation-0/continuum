// One dial σ: gravity's pull fades as w = (1 + βH)^(-σ) when curvature H grows (β = 1/2). Deep down ripples have squared
// speed 1 - 3σ, curvature is capped only if σ > 1, and the mass inside grows as time^(1/σ) for 0 < σ < 1.
const B = 0.5;
export const speed2 = (sigma) => 1 - 3 * sigma; // deep limit of d ln T / d ln r
export const curvature = (H, sigma) => Math.abs(sigma - 1) < 1e-9 ? Math.log1p(B * H) / B : ((1 + B * H) ** (1 - sigma) - 1) / (B * (1 - sigma));
export const cap = (sigma) => (sigma > 1 ? 1 / (B * (sigma - 1)) : Infinity);
export const massPower = (sigma) => (sigma <= 0 ? Infinity : sigma < 1 ? 1 / sigma : 1);
const MAX = 2, MODES = [[3, 1], [7, 0.45], [12, 0.25]];
export default {
  live: true,
  controls: [
    { id: "sigma", label: "How fast gravity's pull fades", min: 0, max: MAX, step: 0.01, value: 0.55, fmt: (v) => v.toFixed(2), act: (s) => { s.clock = 0; } },
    { type: "button", label: "Einstein", act: (s) => { s.set("sigma", 0); s.clock = 0; } }, { type: "button", label: "Last safe ripples", act: (s) => { s.set("sigma", 0.33); s.clock = 0; } }, { type: "button", label: "Curvature capped", act: (s) => { s.set("sigma", 1.6); s.clock = 0; } },
  ],
  init(s) { s.clock = 0; },
  drag(s, g) { const d = s.dial; if (!d || (s.pointer.y > d.y + 30 && !s.grab)) return; s.grab = true; const a = Math.atan2(d.y - s.pointer.y, s.pointer.x - d.x), u = 1 - (a < -Math.PI / 2 ? Math.PI : Math.max(0, a)) / Math.PI; s.set("sigma", Math.round(u * MAX * 100) / 100); s.clock = 0; }, down(s, g) { this.drag(s, g); }, up(s) { s.grab = false; },
  draw(g, s) {
    const { w, h } = g, R = Math.min(w * 0.36, h * 0.4), cx = w / 2, cy = R + 34, sg = s.sigma, c2 = speed2(sg); s.dial = { x: cx, y: cy }; s.clock += g.dt;
    const ang = (v) => Math.PI * (1 + v / MAX), at = (v, r) => [cx + r * Math.cos(ang(v)), cy + r * Math.sin(ang(v))], arc = (a, b, r) => Array.from({ length: 61 }, (_, i) => at(a + ((b - a) * i) / 60, r));
    const good = sg <= 1 / 3, capped = sg > 1, band = (a, b, hue, on) => { for (const [ww, al] of [[26, on ? 0.18 : 0.05], [13, on ? 0.95 : 0.4]]) { g.ctx.lineCap = "butt"; g.ctx.beginPath(); arc(a, b, R).forEach(([x, y], i) => (i ? g.ctx.lineTo(x, y) : g.ctx.moveTo(x, y))); g.ctx.strokeStyle = g.phase(hue, al); g.ctx.lineWidth = ww; g.ctx.stroke(); } };
    g.line(arc(1 / 3, 1, R), g.faint, 13); band(0, 1 / 3, 0.75, good); band(1, MAX, 0.02, capped);
    for (let i = 0; i <= 20; i++) g.line([at(i / 10, R - 13), at(i / 10, R - (i % 5 ? 18 : 23))], g.dim, 1); for (const v of [1 / 3, 1]) g.line([at(v, R - 13), at(v, R + 13)], g.ink, 1.6);
    const tip = at(sg, R - 26); g.line([[cx, cy], tip], g.ink, 3); g.dot(cx, cy, 6); g.glow(...at(sg, R), 34, good ? 0.75 : capped ? 0.02 : 0.25, 1); g.ring(...at(sg, R), 8, g.ink, 2.4);
    const small = R < 130; if (small) g.text("waves fine", cx - R - 13, cy + 16, { size: 13, color: good ? g.ink : g.dim }); else g.text("ripples behave", at(0.17, R + 12)[0] - 4, at(0.17, R + 12)[1] - 12, { size: 13, align: "right", color: good ? g.ink : g.dim }); const c = at(1.5, R + 12); g.text(small ? "capped" : "curvature capped", Math.min(c[0] + 6, w - (small ? 50 : 112)), c[1] - 10, { size: 13, color: capped ? g.ink : g.dim }); g.text("neither", ...((p) => [p[0], p[1] - 6])(at(0.66, R + 16)), { size: 13, align: "right", color: !good && !capped ? g.ink : g.dim });
    g.text(good ? "Good waves, torn centre" : capped ? "Calm centre, wild waves" : "Wild waves, torn centre", cx, cy + (small ? 40 : 30), { size: 17, color: g.ink, align: "center" });
    const top = cy + (small ? 70 : 62), H = h - top - 14, gap = 22, pw = (Math.min(w, 760) - 3 * gap) / 2, xl = cx - gap / 2 - pw, xr = cx + gap / 2, mid = top + H * 0.55;
    // Left: a stretched skin. c² > 0 swings, c² < 0 grows, the finest wrinkles fastest.
    g.text("A ripple", xl, top, { size: 13 }); g.text("The centre", xr, top, { size: 13 }); const root = Math.sqrt(Math.abs(c2)), t = s.clock % (30 / (1 + 12 * root) + 0.6), pts = [];
    for (let i = 0; i <= 160; i++) { const x = i / 160; let u = 0; for (const [n, a] of MODES) { u += a * Math.sin(n * Math.PI * x) * (c2 >= 0 ? Math.cos(n * root * s.clock * 0.9) : 0.28 * Math.cosh(Math.min(12, n * root * t * 0.16))); } u *= H * 0.17; pts.push([xl + x * pw, mid - g.clamp(u, -H * 2, H * 2)]); }
    g.ctx.save(); g.ctx.beginPath(); g.ctx.rect(xl, top + 8, pw, H + 4); g.ctx.clip(); for (const [k, al] of [[1, 1], [0.7, 0.3], [0.4, 0.16]]) g.line(pts.map(([x, y]) => [x, mid + (y - mid) * k]), k === 1 ? g.ink : g.phase(good ? 0.75 : 0.25, al * 2), k === 1 ? 2.4 : 1.2); if (!good) for (let i = 4; i < 160; i += 6) g.glow(...pts[i], 16, 0.25, g.clamp(Math.abs(pts[i][1] - mid) / (H * 0.3))); g.ctx.restore();
    // Right: the depth of the well is the size of the curvature ψ near the centre, on a log scale.
    const depth = (r) => Math.log10(1 + curvature(2 / r ** 3, sg)) / 3.4, wx = xr + pw / 2, y0 = top + H * 0.16, D = H * 0.8, ring = (r) => [wx, y0 + D * Math.min(1.05, depth(r)), (pw / 2) * Math.min(1, r / 3)];
    g.ctx.save(); g.ctx.beginPath(); g.ctx.rect(xr, top + 4, pw, H + 6); g.ctx.clip(); for (let i = 0; i <= 26; i++) { const r = 3 * (1 - i / 27) ** 1.35, [X, Y, q] = ring(r); g.ctx.beginPath(); g.ctx.ellipse(X, Y, q, q * 0.2, 0, 0, 7); g.ctx.strokeStyle = `rgba(243,236,223,${0.2 + 0.55 * i / 26})`; g.ctx.lineWidth = 1.2; g.ctx.stroke(); }
    for (const q of [-1, 1]) g.line(Array.from({ length: 70 }, (_, i) => { const r = 3 * (1 - i / 70) ** 1.35 + 0.02, [X, Y, k] = ring(r); return [X + q * k, Y]; }), g.dim, 1.2); const bottom = ring(0.03)[1]; g.glow(wx, Math.min(bottom, top + H - 4), capped ? 26 : 44, capped ? 0.02 : 0.25, 1); g.ctx.restore();
  },
  read: (s) => [["Ripples", s.sigma <= 1 / 3 ? "behave" : "blow up", s.sigma <= 1 / 3 ? "still" : "moves"], ["Curvature", s.sigma > 1 ? `at most ${cap(s.sigma).toFixed(1)}` : "no limit", s.sigma > 1 ? "still" : "moves"], ["Mass inside grows as", s.sigma === 0 ? "exponential" : s.sigma < 1 ? `time to the ${massPower(s.sigma) >= 10 ? massPower(s.sigma).toFixed(0) : massPower(s.sigma).toFixed(1)}` : "time"]],
  say: (s) => s.sigma <= 1 / 3 ? "Ripples swing and stay small, but the centre has no floor: curvature runs away without limit. Turn the dial up to give it one." : s.sigma > 1 ? "The centre now has a floor, even in this perfectly round model. The price is that every ripple explodes, the finest ones first." : "Too much fading for the ripples, too little for the centre. The two coloured ranges never meet, so no setting in this family gives you both.",
};
