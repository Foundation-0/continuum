// The page: which world is on stage, how the visitor touches it, and what it says.
import { createStage } from "./stage.js";
import { WORLDS } from "./worlds.js";
import { el, buildControls, buildReadings } from "./panel.js";
import { phaseRGB } from "./color.js";

const $ = (q, n = document) => n.querySelector(q), $$ = (q, n = document) => [...n.querySelectorAll(q)];
const still = matchMedia("(prefers-reduced-motion: reduce)").matches, wide = matchMedia("(min-width: 900px)");
const canvas = $("#stage"), marks = $("#marks"), sections = $$("[data-world]");
const small = matchMedia("(pointer: coarse)").matches || innerWidth < 700;

/* The title is a continuum too: its letters share one travelling wave of width and weight. */
const title = $("h1"), letters = title ? [...title.textContent] : [];
if (title) { title.setAttribute("aria-label", title.textContent); title.replaceChildren(...letters.map((c) => el("span", { textContent: c, ariaHidden: "true" }))); }
let titleSeen = true, near = -9;
function wave(t) {
  if (!title || !titleSeen) return;
  [...title.children].forEach((n, i) => {
    const w = 0.5 + 0.5 * Math.sin(i * 0.78 - t * 0.7), pull = Math.exp(-((i - near) ** 2) / 1.6), u = Math.min(1, w * (1 - pull * 0.4) + pull * 0.9);
    n.style.fontVariationSettings = `"wdth" ${(52 + 92 * u).toFixed(1)}, "wght" ${(760 - 600 * w * (1 - pull)).toFixed(0)}`;
  });
}
if (title) { new IntersectionObserver(([e]) => { titleSeen = e.isIntersecting; }).observe(title); addEventListener("pointermove", (e) => { const b = title.getBoundingClientRect(); near = e.clientY > b.top - 90 && e.clientY < b.bottom + 90 ? ((e.clientX - b.left) / b.width) * letters.length - 0.5 : -9; }, { passive: true }); }

/* Consoles: one per chapter, built from the world's own list of controls. */
const states = new Map();
// `quiet` counts seconds of motion since anyone touched anything, so a slow machine still finishes every move.
let current = null, S = null, quiet = 0;
const poke = () => { quiet = 0; };
for (const world of WORLDS) {
  const s = { pointer: {} }, host = $(`[data-world="${world.id}"] .console`); states.set(world, s);
  let dirty = true; s.changed = () => { const d = dirty; dirty = false; return d; };
  const form = el("div", { className: "controls" }), say = el("p", { className: "say" }), rows = el("dl", { className: "readings" });
  say.setAttribute("aria-live", "polite"); buildControls(world, s, form, () => { dirty = true; poke(); });
  world.init?.(s); s.show = buildReadings(rows, say);
  host?.replaceChildren(say, form, rows);
}

/* Which chapter are we in? The one that holds the middle of the window. */
const wheel = $("#wheel"), hand = $("#hand"), links = $$("#chapters a");
function locate() {
  const mid = innerHeight * 0.55; let k = 0; sections.forEach((n, i) => { if (n.getBoundingClientRect().top < mid) k = i; });
  const n = sections[k], b = n.getBoundingClientRect(), u = Math.min(1, Math.max(0, (mid - b.top) / b.height));
  hand?.setAttribute("transform", `rotate(${((k + u) / sections.length) * 360} 20 20)`);
  const world = WORLDS.find((w) => w.id === n.dataset.world);
  // On a small screen the words pass over the figure: dim it, and fold the console down to its controls.
  const over = !wide.matches && $$(".text section", n).some((q) => { const t = q.getBoundingClientRect(); return t.top < innerHeight * 0.72 && t.bottom > innerHeight * 0.22; });
  $(".console", n)?.toggleAttribute("data-fold", over); if (S) S.dimGoal = over ? 0.42 : 1;
  if (world !== current) enter(world, k);
}
function enter(world, k) {
  current = world; poke(); links.forEach((a, i) => (i === k ? a.setAttribute("aria-current", "true") : a.removeAttribute("aria-current")));
  document.documentElement.style.setProperty("--here", `rgb(${phaseRGB(world.hue)})`); marks.replaceChildren(); markNodes = [];
  if (!S) return;
  const [r, g, b] = phaseRGB(world.hue); S.groundGoal = [0.03 + r / 5200, 0.026 + g / 5200, 0.05 + b / 4400]; S.Q = [0, 0, 0, 0]; S.P = [0, 0, 0, 0]; S.waves.fill(0);
  world.enter(S, states.get(world)); aim(); if (still) finish(true);
}
// Less motion was asked for: show each picture already grown, with no show on the way.
function finish(fresh) {
  const s = states.get(current), id = current.id; current.tick?.(S, s, 0);
  if (id === "flock") for (let i = 0; i < 300; i++) { current.tick(S, s, 1 / 30); S.settle(1); }
  S.settle(id === "opening" ? 260 : 2, { fresh: fresh && id === "opening", grow: id !== "pattern" ? 0 : fresh ? 1400 : 400 });
}
const aim = () => { if (!S || !current) return; const full = current.id === "opening"; S.setShift(!full && wide.matches ? 0.36 : 0, full ? 0 : wide.matches ? 0.15 : -0.08); };

/* Labels that ride on the figure. */
let markNodes = [];
function label(world, s) {
  const list = world.marks?.(s) || []; const key = list.map((m) => m.text || m.button).join("|");
  if (marks.dataset.key !== key || markNodes.length !== list.length) { marks.dataset.key = key; markNodes = list.map((m) => (m.button ? el("button", { type: "button", className: "node", ariaLabel: m.button, title: m.button, onclick: m.act }) : el("span", { textContent: m.text }))); marks.replaceChildren(...markNodes); }
  list.forEach((m, i) => { const q = S.project(m.p); markNodes[i].style.transform = `translate(${q.x.toFixed(1)}px, ${q.y.toFixed(1)}px)`; });
}

/* Hands on the stage. */
let drag = null;
canvas.addEventListener("pointerdown", (e) => { drag = { x: e.clientX, y: e.clientY, far: 0 }; poke(); });
addEventListener("pointermove", (e) => {
  if (!S) return; poke();
  S.pointer.x = (e.clientX / innerWidth) * 2 - 1; S.pointer.y = 1 - (e.clientY / innerHeight) * 2; S.pointer.on = e.pointerType === "mouse" && e.target === canvas ? 1 : 0;
  const s = states.get(current); if (current?.point) { if (e.target === canvas && (e.pointerType === "mouse" || drag)) current.point(S, s, e.clientX, e.clientY); else current.point(S, s, -1, -1); }
  if (!drag) return; const dx = e.clientX - drag.x, dy = e.clientY - drag.y; drag.x = e.clientX; drag.y = e.clientY; drag.far += Math.abs(dx) + Math.abs(dy);
  if (["opening", "slits", "golden", "pattern"].includes(current.id)) return;
  S.goal.yaw += dx * 0.006; if (e.pointerType === "mouse") S.goal.pitch = Math.min(1.5, Math.max(-1.5, S.goal.pitch + dy * 0.005));
}, { passive: true });
addEventListener("pointerup", (e) => { if (drag && drag.far < 6 && e.target === canvas) current?.tap?.(S, states.get(current)); drag = null; current?.point?.(S, states.get(current), -1, -1); });
addEventListener("pointercancel", () => { drag = null; });

let last = 0;
function loop(now) {
  requestAnimationFrame(loop); const dt = Math.min(0.05, last ? (now - last) / 1000 : 1 / 60); last = now;
  if (!still || !wave.done) { wave(still ? 1.2 : now / 1000); wave.done = true; }
  if (!current) return; const s = states.get(current);
  const changed = s.changed(); if (changed && S) { current.change?.(S, s, dt); if (still) finish(false); }
  if (S && !S.lost) {
    // A picture that is not moving needs no new frames.
    if (still ? quiet > 0.4 : !current.live && !current.spin && quiet > 9) return;
    quiet += dt;
    if (!still) { S.time += dt; const spin = S.world.spin ?? current.spin; if (spin && !drag) S.goal.yaw += dt * spin; }
    current.tick?.(S, s, still ? 0 : dt); S.frame(dt); label(current, s);
  }
  if (current.read && s.show) s.show(current.read(s, S || { N: 0, share: 1 }), current.say(s), now);
}

/* Navigation */
const menu = $("#chapters"); wheel?.addEventListener("click", () => { const open = menu.toggleAttribute("data-open"); wheel.setAttribute("aria-expanded", String(open)); if (open) $("a", menu)?.focus(); });
addEventListener("keydown", (e) => { if (e.key === "Escape" && menu.hasAttribute("data-open")) { menu.removeAttribute("data-open"); wheel.setAttribute("aria-expanded", "false"); wheel.focus(); } });
menu?.addEventListener("click", (e) => { if (e.target.closest("a")) { menu.removeAttribute("data-open"); wheel.setAttribute("aria-expanded", "false"); } });
document.addEventListener("click", (e) => { if (!e.target.closest("#chapters, #wheel")) { menu?.removeAttribute("data-open"); wheel?.setAttribute("aria-expanded", "false"); } });

/* Start */
// ?points=N draws exactly N points, whatever the machine.
const asked = Number(new URLSearchParams(location.search).get("points")), want = asked || (small ? 65536 : 200704);
try { S = createStage(canvas, { count: want, maxDpr: small ? 1.25 : 1.5, reduced: still, hold: asked > 0 }); } catch (e) { console.error(e); }
document.documentElement.dataset.stage = S ? "on" : "off";
canvas.addEventListener("stagelost", () => { document.documentElement.dataset.stage = "off"; });
const answer = WORLDS.at(-1);
fetch("data/works.json").then((r) => r.json()).then(({ works, themes }) => { Object.assign(answer, { works, themes }); if (current === answer && S) { answer.enter(S, states.get(answer)); aim(); poke(); } }).catch(() => {});
addEventListener("scroll", () => { locate(); poke(); }, { passive: true }); addEventListener("resize", () => { aim(); locate(); poke(); }); locate();
document.addEventListener("visibilitychange", () => { last = 0; poke(); });
requestAnimationFrame(loop);
// A link straight to a chapter lands there; only clicks on this page glide.
addEventListener("load", () => setTimeout(() => { document.documentElement.dataset.ready = ""; }, 300));
window.continuum = { get stage() { return S; }, get world() { return current; }, state: () => states.get(current) };
