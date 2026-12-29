// The atlas: every work as a star, a searchable shelf of all of them, and a
// reading page with a live bench for each.
import { createStage } from "./stage.js";
import { constellation, starMap } from "./worlds.js";
import { mountBench } from "./bench.js";
import { el } from "./panel.js";
import { phaseRGB } from "./color.js";
import { GRADES, articleHTML, listHTML } from "./work-html.js";

const $ = (q, n = document) => n.querySelector(q), $$ = (q, n = document) => [...n.querySelectorAll(q)];
const still = matchMedia("(prefers-reduced-motion: reduce)").matches, wide = matchMedia("(min-width: 900px)"), small = matchMedia("(pointer: coarse)").matches || innerWidth < 700;
const canvas = $("#stage"), marks = $("#marks"), index = $("#index"), reader = $("#reader"), shelves = $("#shelves"), form = $(".find"), tally = $(".tally"), back = $(".back");

const { works, themes } = await (await fetch("data/works.json")).json();
const byId = new Map(works.map((w, i) => [w.id, i])), P = starMap(works, themes), text = works.map((w) => [w.title, w.formal, w.hook, w.first, w.result, themes[w.theme].name, ...w.theorems.flatMap((t) => [t.name, t.plain])].join(" ").toLowerCase());
const centre = Object.keys(themes).map((k) => { const own = P.filter((_, i) => works[i].theme === k), n = own.length || 1; return { key: k, p: [0, 1, 2].map((a) => own.reduce((s, q) => s + q[a], 0) / n).concat(0) }; });

/* The stage */
const asked = Number(new URLSearchParams(location.search).get("points"));
let S = null; try { S = createStage(canvas, { count: asked || (small ? 40000 : 130000), maxDpr: small ? 1.25 : 1.5, reduced: still, hold: asked > 0 }); } catch (e) { console.error(e); }
document.documentElement.dataset.stage = S ? "on" : "off";
canvas.addEventListener("stagelost", () => { document.documentElement.dataset.stage = "off"; });
let shown = new Set(works.map((_, i) => i)), here = -1, hover = -1, drag = null, quiet = 0, spin = 0.05;
const poke = () => { quiet = 0; };
function chart() {
  if (!S) return; S.world = { mode: 0, px: 1.4, gain: here < 0 ? 1.05 : 0.8, rate: 1.5 };
  const near = here < 0 ? shown : new Set([here, ...works[here].related.map((id) => byId.get(id))]);
  constellation(S, works, themes, near); poke(); if (still) S.settle(2);
}
function aim() {
  if (!S) return; const [r, g, b] = here < 0 ? [24, 18, 40] : phaseRGB(themes[works[here].theme].hue).map((x) => x / 5); S.groundGoal = [0.03 + r / 2400, 0.026 + g / 2400, 0.05 + b / 2000];
  if (here < 0) { Object.assign(S.goal, { pitch: 0.2, cam: 3.6, zoom: wide.matches ? 0.94 : 0.95 }); S.setShift(wide.matches ? 0.47 : 0, wide.matches ? -0.02 : 0.42); return; }
  // Turn the chosen star to the front and come closer.
  const [x, y, z] = P[here], turn = Math.atan2(x, z); S.goal.yaw = turn + Math.round((S.view.yaw - turn) / (2 * Math.PI)) * 2 * Math.PI; S.goal.pitch = Math.atan2(y, Math.hypot(x, z)); S.goal.zoom = 1.9; S.setShift(wide.matches ? 0.66 : 0.3, wide.matches ? 0.42 : 0.62);
}

/* Labels: theme names on the map, and the star under the pointer. */
const names = centre.map((c) => el("span", { className: "theme-name", textContent: themes[c.key].name })), ring = el("i", { className: "ring" }), tip = el("span", { className: "tip" }); marks.append(...names, ring, tip); let widths = [];
function label() {
  // Nearer names win: one that would cover another, or the text column, steps back.
  const edge = wide.matches ? form.getBoundingClientRect().right + 12 : 0, taken = [];
  for (const { n, q, w } of names.map((n, i) => ({ n, q: S.project(centre[i].p), w: (widths[i] ||= n.offsetWidth) / 2 })).sort((a, b) => a.q.z - b.q.z)) {
    const free = here < 0 && hover < 0 && q.x - w > edge && !taken.some((t) => Math.abs(t.q.x - q.x) < t.w + w + 8 && Math.abs(t.q.y - q.y) < 24);
    n.style.transform = `translate(${q.x.toFixed(1)}px, ${q.y.toFixed(1)}px) translate(-50%, -50%)`; n.style.opacity = !free ? 0 : q.z < 3.75 ? 1 : 0.4; if (free) taken.push({ q, w });
  }
  const k = hover >= 0 ? hover : here; ring.hidden = tip.hidden = k < 0; if (k < 0) return;
  const q = S.project(P[k]); ring.style.transform = `translate(${q.x.toFixed(1)}px, ${q.y.toFixed(1)}px)`; ring.style.borderColor = `rgb(${phaseRGB(themes[works[k].theme].hue)})`;
  tip.hidden = here >= 0 && hover < 0; if (tip.dataset.k !== String(k)) { tip.dataset.k = k; tip.textContent = works[k].title; }
  const w = tip.offsetWidth; tip.style.transform = `translate(${Math.min(innerWidth - w - 12, Math.max(12, q.x - w / 2)).toFixed(1)}px, ${(q.y - 46).toFixed(1)}px)`;
}
function nearest(x, y, reach) { let best = -1, d = reach; P.forEach((p, i) => { if (!shown.has(i)) return; const q = S.project(p), e = Math.hypot(q.x - x, q.y - y) + (q.z - 3) * 4; if (e < d) { d = e; best = i; } }); return best; }
function setHover(k) { if (k === hover) return; hover = k; canvas.style.cursor = k >= 0 ? "pointer" : ""; $$(".row.lit").forEach((n) => n.classList.remove("lit")); if (k >= 0) $(`#index .row[data-id="${works[k].id}"]`)?.classList.add("lit"); poke(); }

canvas.addEventListener("pointerdown", (e) => { drag = { x: e.clientX, y: e.clientY, far: 0 }; poke(); });
addEventListener("pointermove", (e) => {
  if (!S) return; poke();
  if (!drag) { if (e.pointerType === "mouse" && e.target === canvas && here < 0) setHover(nearest(e.clientX, e.clientY, 34)); return; }
  const dx = e.clientX - drag.x, dy = e.clientY - drag.y; Object.assign(drag, { x: e.clientX, y: e.clientY, far: drag.far + Math.abs(dx) + Math.abs(dy) });
  S.goal.yaw += dx * 0.006; if (e.pointerType === "mouse") S.goal.pitch = Math.min(1.4, Math.max(-1.4, S.goal.pitch + dy * 0.005)); spin = 0;
}, { passive: true });
addEventListener("pointerup", (e) => { if (drag && drag.far < 8 && e.target === canvas && S && here < 0) { const k = nearest(e.clientX, e.clientY, 44); if (k >= 0) location.hash = works[k].id; } drag = null; setTimeout(() => { spin = 0.05; }, 4000); });
addEventListener("pointercancel", () => { drag = null; });

let last = 0;
function loop(now) {
  requestAnimationFrame(loop); const dt = Math.min(0.05, last ? (now - last) / 1000 : 1 / 60); last = now;
  if (!S || S.lost || (still ? quiet > 0.4 : here >= 0 && quiet > 7)) return; quiet += dt;
  if (!still) { S.time += dt; if (here < 0 && hover < 0 && !drag) S.goal.yaw += dt * spin; }
  S.frame(dt); label();
}

/* The shelves */
shelves.innerHTML = listHTML(works, themes); const rows = $$(".row", shelves);
rows.forEach((n) => { const k = byId.get(n.dataset.id); n.addEventListener("pointerenter", (e) => e.pointerType === "mouse" && setHover(k)); n.addEventListener("pointerleave", () => setHover(-1)); n.addEventListener("focusin", () => setHover(k)); n.addEventListener("focusout", () => setHover(-1)); });
$$(".shelf", shelves).forEach((n) => { const t = themes[n.dataset.theme]; n.style.setProperty("--hue", `rgb(${phaseRGB(t.hue)})`); if (t.world !== "answer") n.children[1].append(" ", el("a", { href: `index.html#${t.world}`, textContent: "See it in the journey" })); });
const picked = new Set();
for (const [key, [name]] of Object.entries(GRADES)) {
  const n = works.filter((w) => w.grade === key).length, b = el("button", { type: "button", className: "chip", onclick: () => { picked.has(key) ? picked.delete(key) : picked.add(key); b.setAttribute("aria-pressed", String(picked.has(key))); sift(); } }, el("span", { className: "grade", textContent: name }), ` ${n}`);
  b.firstChild.dataset.g = key; b.setAttribute("aria-pressed", "false"); $(".grades").append(b);
}
let timer = 0; form.addEventListener("input", () => { clearTimeout(timer); timer = setTimeout(sift, 120); }); form.addEventListener("submit", (e) => { e.preventDefault(); sift(); });
function sift() {
  const words = form.q.value.toLowerCase().split(/\s+/).filter(Boolean); shown = new Set(works.map((_, i) => i).filter((i) => (!picked.size || picked.has(works[i].grade)) && words.every((w) => text[i].includes(w))));
  rows.forEach((n) => { n.hidden = !shown.has(byId.get(n.dataset.id)); }); $$(".shelf", shelves).forEach((n) => { n.hidden = !$(".row:not([hidden])", n); });
  const lean = [...shown].reduce((s, i) => s + (works[i].lean || 0), 0);
  tally.textContent = !shown.size ? "Nothing matches. Try a plainer word, or clear a filter." : shown.size === works.length ? `${works.length} works. Lean, a program that accepts nothing on trust, has checked ${lean.toLocaleString("en")} statements in them, as counted by the works themselves.` : `${shown.size} of ${works.length} works${lean ? `, with ${lean.toLocaleString("en")} statements checked by Lean` : ""}.`;
  hover = -1; chart();
}

/* The reading page */
let bench = null, home = 0, turn = 0;
async function route() {
  const id = decodeURIComponent(location.hash.slice(1)), k = byId.get(id) ?? -1, was = here, mine = ++turn;
  if (was < 0 && k >= 0) home = scrollY; bench?.destroy(); bench = null; hover = -1; here = k; index.hidden = k >= 0; reader.hidden = k < 0; back.hidden = k < 0; document.body.classList.toggle("reading", k >= 0);
  if (k < 0) { reader.replaceChildren(); document.title = "All work · Continuum"; if (was >= 0) { scrollTo({ top: home, behavior: "instant" }); $(`#index .row[data-id="${works[was].id}"] a`)?.focus({ preventScroll: true }); } if (was >= 0 || !S?.time) { chart(); aim(); } return; }
  const w = works[k], t = themes[w.theme]; document.title = `${w.title} · Continuum`; reader.style.setProperty("--hue", `rgb(${phaseRGB(t.hue).map((x) => Math.round(x + (255 - x) * 0.22))})`);
  reader.innerHTML = articleHTML(w, { works, themes, bench: true });
  const step = (d) => works[(k + d + works.length) % works.length], nav = el("nav", { className: "turn" }); nav.setAttribute("aria-label", "More works");
  nav.append(...[["Before this", step(-1)], ["Next", step(1)]].map(([s, x]) => el("a", { href: `#${x.id}` }, el("small", { textContent: s }), el("b", { textContent: x.title })))); reader.append(nav);
  if (t.world !== "answer") $(".where", reader).replaceChildren(el("a", { href: `index.html#${t.world}`, textContent: t.name }));
  scrollTo({ top: 0, behavior: "instant" }); $("h1", reader).focus({ preventScroll: true }); chart(); aim();
  const host = $("[data-bench]", reader); try { const { default: def } = await import(`./benches/${w.id}.js`); if (mine === turn) bench = mountBench(host, def, { label: `Interactive picture: ${w.title}` }); } catch (e) { console.error(e); host.remove(); }
}
back.addEventListener("click", (e) => { e.preventDefault(); history.pushState(null, "", location.pathname + location.search); route(); });
addEventListener("keydown", (e) => { if (e.key === "Escape" && here >= 0) back.click(); });
addEventListener("hashchange", route); addEventListener("popstate", () => { if (!location.hash && here >= 0) route(); });
addEventListener("resize", () => { widths = []; aim(); poke(); }); document.fonts?.ready.then(() => { widths = []; }); addEventListener("scroll", () => { poke(); if (S) S.dimGoal = here >= 0 ? (scrollY > innerHeight * 0.3 ? 0.12 : 0.55) : !wide.matches && scrollY > innerHeight * 0.35 ? 0.15 : 1; }, { passive: true });
document.addEventListener("visibilitychange", () => { last = 0; poke(); });
sift(); aim(); await route(); requestAnimationFrame(loop);
window.atlas = { get stage() { return S; }, works, themes, get bench() { return bench; } };
