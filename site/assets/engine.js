// The continuum engine: the small runtime this page runs on, written for
// this repository. No dependencies, no build step. It owns five things:
//
//   place    the reading parameter s. Sections are places along one
//            continuous coordinate; s = 2.4 means "in section 3, most of
//            the way to section 4". Everything that moves with reading
//            (the field, the rail, the margin) reads s and nothing else.
//   frames   one requestAnimationFrame loop for the whole page, paused
//            when nothing visible needs it and when the tab is hidden.
//   scenes   live canvases: sized to the device, drawn only while on
//            screen, given the seconds since they first appeared so they
//            can draw themselves in.
//   palette  the colours canvases use, matched to the CSS tokens of the
//            current theme.
//   theme    auto / light / dark, kept in this browser only.
//
// Under prefers-reduced-motion nothing animates on a clock: scenes draw
// when their inputs change, and s still follows the reader's own scroll.

const root = document.documentElement;
const motionQuery = window.matchMedia("(prefers-reduced-motion: reduce)");
export const reduced = () => motionQuery.matches;

/* ---------- Colour ---------- */

// OKLCH tokens, the same numbers continuum.css uses. Canvas strings are
// converted here so they work in every browser that runs the page.
const TOKENS = {
  dark: {
    bg: [0.142, 0.024, 262], ink: [0.975, 0.008, 262], ink2: [0.895, 0.014, 262], muted: [0.745, 0.024, 262],
    crest: [0.85, 0.115, 200], trough: [0.78, 0.135, 32], node: [0.78, 0.13, 300], ok: [0.84, 0.12, 152], sand: [0.95, 0.045, 85],
  },
  light: {
    bg: [0.972, 0.01, 85], ink: [0.2, 0.035, 262], ink2: [0.29, 0.03, 262], muted: [0.46, 0.028, 262],
    crest: [0.5, 0.115, 225], trough: [0.55, 0.15, 32], node: [0.5, 0.14, 300], ok: [0.5, 0.12, 152], sand: [0.3, 0.05, 262],
  },
};

const gamma = (x) => (x <= 0.0031308 ? 12.92 * x : 1.055 * Math.pow(x, 1 / 2.4) - 0.055);
const clamp01 = (v) => Math.min(1, Math.max(0, v));

/** OKLCH to sRGB bytes; out-of-gamut colours lose chroma, never hue. */
export function oklch([L, C, h]) {
  const rad = (h * Math.PI) / 180;
  const lin = (c) => {
    const a = c * Math.cos(rad), b = c * Math.sin(rad);
    const l = (L + 0.3963377774 * a + 0.2158037573 * b) ** 3;
    const m = (L - 0.1055613458 * a - 0.0638541728 * b) ** 3;
    const s = (L - 0.0894841775 * a - 1.291485548 * b) ** 3;
    return [4.0767416621 * l - 3.3077115913 * m + 0.2309699292 * s, -1.2684380046 * l + 2.6097574011 * m - 0.3413193965 * s, -0.0041960863 * l - 0.7034186147 * m + 1.707614701 * s];
  };
  let c = C;
  const fits = (cc) => lin(cc).every((v) => v >= -1e-4 && v <= 1 + 1e-4);
  if (!fits(c)) { let lo = 0, hi = c; for (let i = 0; i < 20; i += 1) { const mid = (lo + hi) / 2; if (fits(mid)) lo = mid; else hi = mid; } c = lo; }
  return lin(c).map((v) => Math.round(clamp01(gamma(clamp01(v))) * 255));
}

function makePalette(light) {
  const T = light ? TOKENS.light : TOKENS.dark;
  const rgb = Object.fromEntries(Object.entries(T).map(([k, v]) => [k, oklch(v)]));
  const css = (k) => (a = 1) => `rgb(${rgb[k][0]} ${rgb[k][1]} ${rgb[k][2]} / ${clamp01(a).toFixed(3)})`;
  const voices = ["crest", "trough", "node", "ok"];
  return {
    light, rgb,
    ink: css("ink")(), ink2: css("ink2")(), muted: css("muted")(),
    line: css("ink")(light ? 0.22 : 0.18), faint: css("ink")(light ? 0.08 : 0.07),
    crest: css("crest"), trough: css("trough"), node: css("node"), ok: css("ok"), sand: css("sand"),
    voice: (i = 0, a = 1) => css(voices[((i % voices.length) + voices.length) % voices.length])(a),
    /** A signed value in [-1, 1]: crest above zero, trough below. */
    phase: (v, a = 1) => css(v >= 0 ? "crest" : "trough")(a * Math.min(1, Math.abs(v))),
  };
}

let pal = makePalette(root.dataset.theme === "light");
const paletteHooks = new Set();
export const palette = () => pal;
export function onPalette(fn) { paletteHooks.add(fn); return () => paletteHooks.delete(fn); }

/* ---------- Theme ---------- */

const THEME_KEY = "continuum-theme";
const systemLight = window.matchMedia("(prefers-color-scheme: light)");

function applyTheme() {
  let pref = "auto";
  try { pref = localStorage.getItem(THEME_KEY) || "auto"; } catch { /* not kept */ }
  const light = pref === "light" || (pref === "auto" && systemLight.matches);
  root.dataset.theme = light ? "light" : "dark";
  root.dataset.pref = pref;
  pal = makePalette(light);
  for (const fn of paletteHooks) fn(pal);
  invalidateAll();
  return pref;
}

export function initTheme(button) {
  const label = (pref) => {
    if (!button) return;
    button.textContent = pref;
    button.setAttribute("aria-label", `Theme: ${pref}. Activate to change.`);
  };
  label(applyTheme());
  systemLight.addEventListener("change", () => label(applyTheme()));
  button?.addEventListener("click", () => {
    const order = ["auto", "light", "dark"];
    const next = order[(order.indexOf(root.dataset.pref || "auto") + 1) % order.length];
    try { if (next === "auto") localStorage.removeItem(THEME_KEY); else localStorage.setItem(THEME_KEY, next); } catch { /* not kept */ }
    label(applyTheme());
  });
}

/* ---------- Place: the reading parameter s ---------- */

export const place = { s: 0, i: 0, j: 0, u: 0, sections: [] };
const placeHooks = new Set();
export function onPlace(fn) { placeHooks.add(fn); fn(place); return () => placeHooks.delete(fn); }

const smooth = (x) => { const u = clamp01(x); return u * u * (3 - 2 * u); };

function readPlace() {
  const secs = place.sections;
  if (!secs.length) return;
  const probe = window.scrollY + window.innerHeight * 0.4;
  let i = 0;
  while (i + 1 < secs.length && secs[i + 1].offsetTop <= probe) i += 1;
  const top = secs[i].offsetTop;
  const next = secs[i + 1] ? secs[i + 1].offsetTop : top + secs[i].offsetHeight;
  const frac = clamp01((probe - top) / Math.max(1, next - top));
  // Each section holds its own form while it is read and deforms toward
  // the next over its last stretch, so s is continuous and never jumps.
  const u = probe < top ? 0 : smooth((frac - 0.55) / 0.45);
  const j = Math.min(secs.length - 1, i + 1);
  Object.assign(place, { s: i + (j > i ? u : 0), i, j, u: j > i ? u : 0 });
  for (const fn of placeHooks) fn(place);
}

export function trackSections(selector) {
  place.sections = [...document.querySelectorAll(selector)];
  addEventListener("scroll", readPlace, { passive: true });
  addEventListener("resize", readPlace);
  readPlace();
  return place;
}

/* ---------- Frames and scenes ---------- */

const frameHooks = new Set();
const scenes = [];
let raf = 0, last = 0;

const io = "IntersectionObserver" in window
  ? new IntersectionObserver((entries) => {
      for (const e of entries) {
        const s = scenes.find((x) => x.canvas === e.target);
        if (s) { s.visible = e.isIntersecting; if (s.visible) { s.dirty = true; kick(); } }
      }
    }, { rootMargin: "80px" })
  : null;
const ro = "ResizeObserver" in window ? new ResizeObserver(() => invalidateAll()) : null;

export function onFrame(fn) { frameHooks.add(fn); kick(); return () => frameHooks.delete(fn); }

/**
 * Register a live canvas. draw(ctx, info) works in CSS pixels; info is
 * { w, h, t, dt, pal, reduced }, with t the seconds since the canvas first
 * came on screen (large and fixed under reduced motion: draw the settled
 * state). Returns { invalidate() } to ask for a redraw after input.
 */
export function scene(canvas, draw) {
  const ctx = canvas.getContext("2d");
  if (!ctx) return { invalidate() {} };
  // A scene is a draw function, or an object with a frame method.
  const fn = typeof draw === "function" ? draw : draw.frame.bind(draw);
  const s = { canvas, ctx, draw: fn, visible: !io, dirty: true, born: null };
  scenes.push(s);
  io?.observe(canvas);
  ro?.observe(canvas);
  kick();
  return { invalidate() { s.dirty = true; kick(); } };
}

export function invalidateAll() { for (const s of scenes) s.dirty = true; kick(); }

export function kick() { if (!raf) raf = requestAnimationFrame(tick); }

function tick(now) {
  raf = 0;
  const dt = last ? Math.min(0.1, (now - last) / 1000) : 0;
  last = now;
  const still = reduced();
  for (const fn of frameHooks) fn(now, dt);
  let live = false;
  for (const s of scenes) {
    if (!s.visible) continue;
    live = true;
    if (still && !s.dirty) continue;
    const cw = s.canvas.clientWidth, ch = s.canvas.clientHeight;
    if (cw < 2 || ch < 2) continue;
    const dpr = Math.min(2, window.devicePixelRatio || 1);
    const W = Math.round(cw * dpr), H = Math.round(ch * dpr);
    if (s.canvas.width !== W || s.canvas.height !== H) { s.canvas.width = W; s.canvas.height = H; }
    if (s.born == null) s.born = now;
    s.ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    s.dirty = false;
    try {
      s.draw(s.ctx, { w: cw, h: ch, t: still ? 600 : (now - s.born) / 1000, dt, pal, reduced: still });
    } catch (e) { console.error("scene", e); s.visible = false; }
  }
  if (!still && (live || frameHooks.size)) kick();
  else if (still && scenes.some((s) => s.visible && s.dirty)) kick();
}

motionQuery.addEventListener("change", () => { root.classList.toggle("still", reduced()); invalidateAll(); });
root.classList.toggle("still", reduced());
document.addEventListener("visibilitychange", () => { last = 0; if (!document.hidden) kick(); });
