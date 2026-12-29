// The bench: a small live instrument on a 2D canvas. Every work in the atlas
// has one. A bench is a plain object (see benches/*.js); this file gives it a
// canvas, controls, a pointer, live readings and a drawing kit.
import { INK, DIM, FAINT, GROUND, phase, phaseRGB } from "./color.js";
import { el, buildControls, buildReadings } from "./panel.js";

const reduced = () => matchMedia("(prefers-reduced-motion: reduce)").matches;

// Drawing kit handed to draw(). Units are CSS pixels; the canvas is w × h.
function kit(ctx) {
  const g = {
    ctx, w: 0, h: 0, t: 0, dt: 0, ink: INK, dim: DIM, faint: FAINT, ground: GROUND, phase, phaseRGB,
    clamp: (x, a = 0, b = 1) => Math.min(b, Math.max(a, x)), lerp: (a, b, u) => a + (b - a) * u,
    line(pts, color = INK, width = 1.5, close = false) {
      ctx.beginPath(); pts.forEach(([x, y], i) => (i ? ctx.lineTo(x, y) : ctx.moveTo(x, y))); if (close) ctx.closePath();
      ctx.strokeStyle = color; ctx.lineWidth = width; ctx.lineJoin = ctx.lineCap = "round"; ctx.stroke(); },
    fill(pts, color) { ctx.beginPath(); pts.forEach(([x, y], i) => (i ? ctx.lineTo(x, y) : ctx.moveTo(x, y))); ctx.closePath(); ctx.fillStyle = color; ctx.fill(); },
    dash(a, b, color = FAINT, width = 1) { ctx.save(); ctx.setLineDash([3, 5]); g.line([a, b], color, width); ctx.restore(); },
    dot(x, y, r = 4, color = INK) { ctx.beginPath(); ctx.arc(x, y, Math.max(0, r), 0, 7); ctx.fillStyle = color; ctx.fill(); },
    ring(x, y, r, color = INK, width = 1.5) { ctx.beginPath(); ctx.arc(x, y, Math.max(0, r), 0, 7); ctx.strokeStyle = color; ctx.lineWidth = width; ctx.stroke(); },
    // A light: hue is a phase in [0,1), strength 0..1. Lights add.
    glow(x, y, r, hue = 0, strength = 1) {
      const [R, G, B] = phaseRGB(hue), s = g.clamp(strength), a = (k) => `rgba(${R},${G},${B},${k * s})`;
      ctx.save(); ctx.globalCompositeOperation = "lighter"; const q = ctx.createRadialGradient(x, y, 0, x, y, r);
      q.addColorStop(0, a(0.95)); q.addColorStop(0.18, a(0.5)); q.addColorStop(0.5, a(0.12)); q.addColorStop(1, a(0));
      ctx.fillStyle = q; ctx.fillRect(x - r, y - r, 2 * r, 2 * r); ctx.restore(); },
    arrow(x0, y0, x1, y1, color = INK, width = 2, head = 9) {
      const a = Math.atan2(y1 - y0, x1 - x0), L = Math.hypot(x1 - x0, y1 - y0), k = Math.min(head, L * 0.6);
      g.line([[x0, y0], [x1 - Math.cos(a) * k * 0.7, y1 - Math.sin(a) * k * 0.7]], color, width);
      g.fill([[x1, y1], [x1 - k * Math.cos(a - 0.42), y1 - k * Math.sin(a - 0.42)], [x1 - k * Math.cos(a + 0.42), y1 - k * Math.sin(a + 0.42)]], color); },
    text(s, x, y, { size = 14, color = DIM, align = "left", mono = false, weight = 400, base = "alphabetic" } = {}) {
      ctx.font = `${weight} ${size}px ${mono ? '"JetBrains Mono", monospace' : '"Source Serif 4", Georgia, serif'}`; ctx.textAlign = align; ctx.textBaseline = base; ctx.fillStyle = color; ctx.fillText(s, x, y); },
    // Map data coordinates to a box; returns {X, Y, invX, invY} and draws nothing.
    frame(x, y, w, h, [x0, x1], [y0, y1]) { return { x, y, w, h, X: (v) => x + ((v - x0) / (x1 - x0)) * w, Y: (v) => y + h - ((v - y0) / (y1 - y0)) * h, invX: (p) => x0 + ((p - x) / w) * (x1 - x0), invY: (p) => y0 + ((y + h - p) / h) * (y1 - y0) }; },
    // A function graph inside a frame.
    plot(f, fn, x0, x1, color = INK, width = 2, n = 200) { const pts = []; for (let i = 0; i <= n; i++) { const u = x0 + ((x1 - x0) * i) / n, v = fn(u); if (Number.isFinite(v)) pts.push([f.X(u), g.clamp(f.Y(v), f.y - 40, f.y + f.h + 40)]); } g.line(pts, color, width); },
    axes(f, { x = "", y = "" } = {}) { g.line([[f.x, f.y], [f.x, f.y + f.h], [f.x + f.w, f.y + f.h]], FAINT, 1); if (x) g.text(x, f.x + f.w, f.y + f.h + 18, { size: 13, align: "right" }); if (y) g.text(y, f.x + 6, f.y + 6, { size: 13, base: "top" }); },
    // Orthographic-ish 3D: returns a projector p -> [x, y, depth] around a centre.
    view3(cx, cy, scale, yaw, pitch, persp = 6) { const a = Math.cos(yaw), b = Math.sin(yaw), c = Math.cos(pitch), d = Math.sin(pitch);
      return ([x, y, z]) => { const X = a * x + b * z, Z0 = -b * x + a * z, Y = c * y - d * Z0, Z = d * y + c * Z0, k = persp / (persp - Z); return [cx + X * scale * k, cy - Y * scale * k, Z]; }; },
  };
  return g;
}

export function mountBench(host, def, { label = "" } = {}) {
  const canvas = el("canvas", { className: "bench-canvas" }), ctx = canvas.getContext("2d"), g = kit(ctx);
  canvas.setAttribute("role", "img"); if (label) canvas.setAttribute("aria-label", label);
  const say = el("p", { className: "bench-say" }), readings = el("dl", { className: "readings" }), form = el("div", { className: "controls" });
  say.setAttribute("aria-live", "polite");
  const s = { pointer: { x: 0, y: 0, down: false, over: false, just: false } };
  let dirty = true, dead = false, raf = 0, last = 0, seen = true, drawing = false;
  // A bench may change its own state while it draws; that asks for one more frame, never two.
  const poke = () => { dirty = true; if (!raf && !dead && !drawing) raf = requestAnimationFrame(loop); };
  buildControls(def, s, form, poke);
  const show = buildReadings(readings, say);
  host.replaceChildren(el("div", { className: "bench-view" }, canvas), say, form, readings);
  def.init?.(s, g);

  const at = (e) => { const b = canvas.getBoundingClientRect(); s.pointer.x = e.clientX - b.left; s.pointer.y = e.clientY - b.top; };
  if (def.drag) canvas.classList.add("grab");
  if (def.touch) canvas.style.touchAction = def.touch;
  canvas.addEventListener("pointerdown", (e) => { at(e); s.pointer.down = s.pointer.just = true; if (def.drag) canvas.setPointerCapture(e.pointerId); def.down?.(s, g); poke(); });
  canvas.addEventListener("pointermove", (e) => { const px = s.pointer.x, py = s.pointer.y; at(e); s.pointer.over = true; if (s.pointer.down) def.drag?.(s, g, s.pointer.x - px, s.pointer.y - py); poke(); });
  const up = () => { s.pointer.down = false; def.up?.(s, g); poke(); };
  canvas.addEventListener("pointerup", up); canvas.addEventListener("pointercancel", up); canvas.addEventListener("pointerleave", () => { s.pointer.over = false; poke(); });

  function draw(now) {
    const dpr = Math.min(2, devicePixelRatio || 1), w = canvas.clientWidth, h = canvas.clientHeight;
    if (!w) return;
    if (canvas.width !== Math.round(w * dpr) || canvas.height !== Math.round(h * dpr)) { canvas.width = Math.round(w * dpr); canvas.height = Math.round(h * dpr); def.resize?.(s, g); }
    g.w = w; g.h = h; g.dt = Math.min(0.05, last ? (now - last) / 1000 : 1 / 60); g.t += reduced() ? 0 : g.dt; last = now;
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0); ctx.globalCompositeOperation = "source-over"; ctx.globalAlpha = 1; if (!def.trails) ctx.clearRect(0, 0, w, h);
    def.draw(g, s); s.pointer.just = false;
    if (!show(def.read?.(s, g) || [], def.say?.(s, g) || "", now)) dirty = true;
  }
  function loop(now) {
    raf = 0; if (dead) return;
    if (seen) { dirty = false; drawing = true; try { draw(now); } finally { drawing = false; } }
    if (seen && (dirty || (def.live && !reduced()))) raf = requestAnimationFrame(loop);
  }
  const io = new IntersectionObserver(([e]) => { seen = e.isIntersecting; if (seen) { last = 0; poke(); } }); io.observe(canvas);
  const ro = new ResizeObserver(poke); ro.observe(canvas); document.fonts?.ready.then(poke); poke();
  return { state: s, destroy() { dead = true; cancelAnimationFrame(raf); io.disconnect(); ro.disconnect(); } };
}
