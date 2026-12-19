// The continuum page. One document, one medium (the Eido loom), and four
// instruments that compute the page's claims live:
//
//   frame     the style point (Eido D1): twist your probe; hue is a
//             circular mean, and no number on the page moves with it.
//   quotient  four points under a projective probe: coordinates move,
//             the cross-ratio does not (continuum-math.js).
//   slits     two-slit probe coupling and the Sorkin triple-slit test,
//             with the scaling that separates looped from Kerr.
//   scale     block averaging with the commutation defect printed for
//             the naive and the renormalised macro dynamics.
//   atlas     the exact instruments now on main through pull request 16 as a value field:
//             cell area is file size in bytes, nothing else.
//
// Reading is Eido D6: the whole article condenses as it is skimmed
// (condensed.json, authored ahead of time), on the reading score, with
// the panel's off switch. Without the variants it falls back to the
// plain reading weave, exactly as on the Eido site.

import { mixAestheticPresets } from "../../src/aesthetic-mixer.js";
import { mountSimplexPad } from "../../src/simplex-pad.js";
import { layoutCells, layerThreads, hitTest } from "../../src/cell-layout.js";
import { setupReadingWeave } from "../../src/reading-weave.js";
import { loadCondensed, setupCondense } from "../../src/condense.js";
import { scene, setHue, mediumState, onFrame, onPalette, reduced } from "./loom.js";
import { threadDisplacement } from "./loom-core.js";
import {
  PROBE_POINTS, crossRatio, mobius,
  visibility, sorkin, twoSlitIntensity, screenU, SLITS,
  FIELD, emergence,
} from "./continuum-math.js";

const $ = (sel, el = document) => el.querySelector(sel);
const $$ = (sel, el = document) => [...el.querySelectorAll(sel)];
const MONO = '"JetBrains Mono Variable", ui-monospace, "SF Mono", Menlo, monospace';
const scenes = [];
const track = (handle) => { scenes.push(handle); return handle; };
const fmt = (v, d = 4) => (Math.abs(v) !== 0 && Math.abs(v) < 1e-3 ? v.toExponential(2) : v.toFixed(d));

/* ---------- The medium, written out ---------- */

function paintMedium() {
  const el = $("#medium-eq");
  if (!el) return;
  const m = mediumState();
  el.textContent =
    `y(x, t) = Σ aₙ · sin(nπx / W) · cos(2π·n·f₁·t + n·φᵢ)     n = 1 … ${m.amps.length}\n` +
    `f₁ = ${m.f1.toFixed(3)} Hz   t = ${m.t.toFixed(1)} s   ${m.threads} threads   a = ${m.amps.map((a) => a.toFixed(2)).join("  ")}`;
}

/* ---------- Your frame: style as a point (Eido D1) ---------- */

// Two presets sit at hue 0.95 and 0.05, five percent apart on the
// circle and ninety apart on a line, so the circular mean is visible:
// blending them stays red, where a linear average would give cyan.
const PRESETS = {
  wave: { rounding: 0.9, density: 0.35, hue: 0.5444, contrast: 0.06 },
  grid: { rounding: 0.0, density: 0.9, hue: 0.05, contrast: 0.02 },
  grain: { rounding: 0.45, density: 0.15, hue: 0.95, contrast: 0.22 },
};
const PRESET_NAMES = Object.keys(PRESETS);
const frameState = { w: [0.6, 0.2, 0.2] };

function applyFrame() {
  const v = mixAestheticPresets(PRESETS, Object.fromEntries(PRESET_NAMES.map((n, i) => [n, frameState.w[i]])));
  setHue(v.hue * 360);
  const root = document.documentElement.style;
  root.setProperty("--rounding", v.rounding.toFixed(4));
  root.setProperty("--density", v.density.toFixed(4));
  root.setProperty("--contrast", v.contrast.toFixed(4));
  const el = $("#frame-state");
  if (el) {
    el.textContent =
      `w [${frameState.w.map((x) => x.toFixed(2)).join(", ")}]  Σ ${frameState.w.reduce((a, b) => a + b, 0).toFixed(2)}\n` +
      `hue ${(v.hue * 360).toFixed(0)}°  rounding ${v.rounding.toFixed(2)}  density ${v.density.toFixed(2)}  contrast ${v.contrast.toFixed(2)}`;
  }
  return v;
}

function initFrame() {
  const host = $("#frame-pad");
  if (!host) return;
  mountSimplexPad(host, {
    labels: ["Wave", "Grid", "Grain"],
    weights: frameState.w,
    hues: PRESET_NAMES.map((n) => PRESETS[n].hue),
    onChange: (w) => { frameState.w = w; applyFrame(); },
  });
  applyFrame();
}

/* ---------- Quotient out the observer: the cross-ratio ---------- */

const probe = { alpha: 1.6, beta: 0.8, gamma: 0.22 };

function paintQuotient() {
  const el = $("#quotient-numbers");
  if (!el) return;
  const ys = PROBE_POINTS.map((x) => mobius(x, probe));
  const cr0 = crossRatio(PROBE_POINTS);
  const cr1 = crossRatio(ys);
  el.textContent =
    `x        ${PROBE_POINTS.map((v) => v.toFixed(3).padStart(8)).join(" ")}\n` +
    `φ(x)     ${ys.map((v) => v.toFixed(3).padStart(8)).join(" ")}\n` +
    `(A,B;C,D) = ${cr0.toFixed(10)}   through the probe = ${cr1.toFixed(10)}   |Δ| = ${Math.abs(cr1 - cr0).toExponential(1)}`;
}

function initQuotient() {
  const canvas = $("#quotient-stage");
  if (!canvas) return;
  const handle = track(scene(canvas, {
    frame(ctx, { w, h, pal, t }) {
      ctx.clearRect(0, 0, w, h);
      const ys = PROBE_POINTS.map((x) => mobius(x, probe));
      const y0 = h * 0.28, y1 = h * 0.74;
      const L = w * 0.06, R = w * 0.94;
      const span = (pts) => { const lo = Math.min(...pts), hi = Math.max(...pts); return (v) => L + 0.04 * (R - L) + ((v - lo) / (hi - lo || 1)) * 0.92 * (R - L); };
      const X0 = span(PROBE_POINTS), X1 = span(ys);
      const grow = reduced() ? 1 : Math.min(1, t / 1.1);
      // Two rulers: the line as given, and the line through the probe.
      for (const [y, label] of [[y0, "x · as given"], [y1, "φ(x) · through the probe"]]) {
        ctx.strokeStyle = pal.line;
        ctx.lineWidth = 1;
        ctx.beginPath(); ctx.moveTo(L, y); ctx.lineTo(R, y); ctx.stroke();
        for (let k = 0; k <= 40; k += 1) {
          const x = L + (k / 40) * (R - L);
          const tall = k % 10 === 0 ? 7 : k % 5 === 0 ? 4.5 : 2.5;
          ctx.beginPath(); ctx.moveTo(x, y - tall); ctx.lineTo(x, y + tall); ctx.stroke();
        }
        ctx.font = `500 10px ${MONO}`;
        ctx.fillStyle = pal.muted;
        ctx.fillText(label.toUpperCase(), L, y - 16);
      }
      // Threads joining each point to its image: what the probe does.
      PROBE_POINTS.forEach((x, i) => {
        const g = ctx.createLinearGradient(0, y0, 0, y1);
        g.addColorStop(0, pal.voice(i, 0.6));
        g.addColorStop(1, pal.voice(i, 0.15));
        ctx.strokeStyle = g;
        ctx.lineWidth = 1.2;
        ctx.beginPath();
        ctx.moveTo(X0(x), y0 + 9);
        ctx.bezierCurveTo(X0(x), (y0 + y1) / 2, X1(ys[i]), (y0 + y1) / 2, X0(x) + (X1(ys[i]) - X0(x)) * grow, y0 + 9 + (y1 - y0 - 18) * grow);
        ctx.stroke();
      });
      ctx.font = `600 11px ${MONO}`;
      for (const [pts, X, y] of [[PROBE_POINTS, X0, y0], [ys, X1, y1]]) {
        pts.forEach((v, i) => {
          const x = X(v);
          ctx.save();
          ctx.shadowColor = pal.voice(i, 0.9);
          ctx.shadowBlur = 12;
          ctx.fillStyle = pal.voice(i, 1);
          ctx.beginPath(); ctx.arc(x, y, 4.5, 0, Math.PI * 2); ctx.fill();
          ctx.restore();
          ctx.strokeStyle = pal.voice(i, 0.45);
          ctx.beginPath(); ctx.arc(x, y, 8.5, 0, Math.PI * 2); ctx.stroke();
          ctx.fillStyle = pal.ink2 || pal.ink;
          ctx.fillText("ABCD"[i], x - 3.5, y + 24);
        });
      }
    },
  }));
  const bind = (id, key) => {
    const input = $(id);
    if (!input) return;
    input.addEventListener("input", () => {
      probe[key] = Number(input.value);
      const out = $(`${id}-out`);
      if (out) out.textContent = probe[key].toFixed(2);
      paintQuotient();
      handle.invalidate();
    });
  };
  bind("#probe-alpha", "alpha");
  bind("#probe-beta", "beta");
  bind("#probe-gamma", "gamma");
  paintQuotient();
}

/* ---------- Subtractive selection: slits and the Sorkin test ---------- */

const slitState = { mode: "two", gamma: 0.5, coupling: 0.35, eta: 0.05, lambda: 1 };

function slitCurves() {
  if (slitState.mode === "two") return { P: twoSlitIntensity(slitState.gamma), I3: null, s: null };
  const s = sorkin({
    mode: slitState.mode,
    g: slitState.mode === "looped" ? slitState.coupling : 0,
    eta: slitState.mode === "kerr" ? slitState.eta : 0,
    lambda: slitState.lambda,
  });
  return { P: s.Pabc, I3: s.I3, s };
}

function paintSlits() {
  const el = $("#slit-numbers");
  if (!el) return;
  if (slitState.mode === "two") {
    const { V, D } = visibility(slitState.gamma);
    el.textContent =
      `γ = ${slitState.gamma.toFixed(2)}   V = (1 − γ²)/(1 + γ²) = ${V.toFixed(4)}   D = 2γ/(1 + γ²) = ${D.toFixed(4)}\n` +
      `V² + D² = ${(V * V + D * D).toFixed(6)}   (pure probe bath; a mixed bath gives < 1)`;
    return;
  }
  const { s } = slitCurves();
  const what = slitState.mode === "looped" ? `g = ${slitState.coupling.toFixed(2)}` : slitState.mode === "kerr" ? `η = ${slitState.eta.toFixed(2)}` : "no coupling";
  el.textContent =
    `${slitState.mode}   ${what}   λ = ${slitState.lambda}\n` +
    `∫|I_ABC| du = ${fmt(s.intI3, 6)}   κ₃ = ∫|I_ABC| / Σ∫|I_pairs| = ${fmt(s.kappa3, 6)}   max P_ABC = ${s.maxP.toFixed(2)}`;
}

function initSlits() {
  const canvas = $("#slit-stage");
  if (!canvas) return;
  const handle = track(scene(canvas, {
    frame(ctx, { w, h, pal, t }) {
      ctx.clearRect(0, 0, w, h);
      const { P, I3 } = slitCurves();
      const maxP = Math.max(...P, 1e-9);
      const base = h * 0.9;
      const X = (i) => (i / (SLITS.N - 1)) * w;
      const Y = (v) => base - (v / maxP) * h * 0.74;
      // Screen coordinate rule.
      ctx.strokeStyle = pal.line;
      ctx.lineWidth = 1;
      ctx.beginPath(); ctx.moveTo(0, base); ctx.lineTo(w, base); ctx.stroke();
      for (let k = 0; k <= 48; k += 1) {
        const x = (k / 48) * w;
        const tall = k % 12 === 0 ? 7 : k % 4 === 0 ? 4 : 2;
        ctx.beginPath(); ctx.moveTo(x, base); ctx.lineTo(x, base + tall); ctx.stroke();
      }
      // The pattern arrives from the centre outward, like light reaching a plate.
      const reach = reduced() ? 1 : Math.min(1, t / 1.6);
      const mid = (SLITS.N - 1) / 2;
      const i0 = Math.floor(mid - reach * mid), i1 = Math.ceil(mid + reach * mid);
      const path = new Path2D();
      for (let i = i0; i <= i1; i += 1) { const x = X(i), y = Y(P[i]); if (i === i0) path.moveTo(x, y); else path.lineTo(x, y); }
      const fill = new Path2D(path);
      fill.lineTo(X(i1), base); fill.lineTo(X(i0), base); fill.closePath();
      const g = ctx.createLinearGradient(0, base - h * 0.74, 0, base);
      g.addColorStop(0, pal.crest(0.32));
      g.addColorStop(1, pal.crest(0));
      ctx.fillStyle = g;
      ctx.fill(fill);
      ctx.save();
      ctx.shadowColor = pal.crest(0.8);
      ctx.shadowBlur = 10;
      ctx.strokeStyle = pal.crest(0.95);
      ctx.lineWidth = 1.6;
      ctx.stroke(path);
      ctx.restore();
      if (I3) {
        const maxI = Math.max(...[...I3].map(Math.abs), 1e-12);
        ctx.strokeStyle = pal.trough(0.9);
        ctx.lineWidth = 1.3;
        ctx.setLineDash([4, 3]);
        ctx.beginPath();
        for (let i = i0; i <= i1; i += 1) {
          const x = X(i);
          const y = base - (I3[i] / maxI) * h * 0.22;
          if (i === i0) ctx.moveTo(x, y); else ctx.lineTo(x, y);
        }
        ctx.stroke();
        ctx.setLineDash([]);
      }
      ctx.font = `500 10px ${MONO}`;
      ctx.fillStyle = pal.crest(1);
      ctx.fillText(slitState.mode === "two" ? "— P(u) · TWO SLITS" : "— P_ABC(u)", 8, 16);
      if (I3) { ctx.fillStyle = pal.trough(1); ctx.fillText("- - I_ABC(u) · SCALED TO FIT", 8, 32); }
      void screenU;
    },
  }));
  const refresh = () => { paintSlits(); handle.invalidate(); };
  $$("[data-slit-mode]").forEach((btn) => {
    btn.addEventListener("click", () => {
      slitState.mode = btn.dataset.slitMode;
      $$("[data-slit-mode]").forEach((b) => b.setAttribute("aria-pressed", String(b === btn)));
      refresh();
    });
  });
  $$("[data-lambda]").forEach((btn) => {
    btn.addEventListener("click", () => {
      slitState.lambda = Number(btn.dataset.lambda);
      $$("[data-lambda]").forEach((b) => b.setAttribute("aria-pressed", String(b === btn)));
      refresh();
    });
  });
  const bindRange = (id, fn) => {
    const input = $(id);
    if (!input) return;
    input.addEventListener("input", () => {
      fn(Number(input.value));
      const out = $(`${id}-out`);
      if (out) out.textContent = Number(input.value).toFixed(2);
      refresh();
    });
  };
  bindRange("#slit-gamma", (v) => { slitState.gamma = v; });
  bindRange("#slit-coupling", (v) => { slitState.coupling = v; slitState.eta = v * 0.15; });
  paintSlits();
}

/* ---------- The vertical axis: coarse-graining ---------- */

const scaleState = { b: 4 };

function paintScale() {
  const el = $("#scale-numbers");
  if (!el) return;
  const e = emergence(scaleState.b);
  el.textContent =
    `b = ${e.b}   grid ${FIELD.N}×${FIELD.N} → ${e.m}×${e.m}\n` +
    `δ_emg (same ν) = ${e.delta.toFixed(4)}   δ_emg (ν/b²) = ${e.deltaScaled.toFixed(4)}\n` +
    `mode (2,1): ${e.lowBefore.toFixed(3)} → ${e.lowAfter.toFixed(3)}   mode (11,9): ${e.highBefore.toFixed(3)} → ${e.highAfter.toFixed(3)}   variance ${e.varBefore.toFixed(3)} → ${e.varAfter.toFixed(3)}`;
}

function initScale() {
  const canvas = $("#scale-stage");
  if (!canvas) return;
  const handle = track(scene(canvas, {
    frame(ctx, { w, h, pal }) {
      ctx.clearRect(0, 0, w, h);
      const e = emergence(scaleState.b);
      const m = e.m;
      const side = Math.min(w, h) * 0.96;
      const ox = (w - side) / 2;
      const oy = (h - side) / 2;
      const cell = side / m;
      let lo = Infinity, hi = -Infinity;
      for (const v of e.coarse) { if (v < lo) lo = v; if (v > hi) hi = v; }
      const mid = (lo + hi) / 2;
      const span = (hi - lo) / 2 || 1;
      for (let i = 0; i < m; i += 1) {
        for (let j = 0; j < m; j += 1) {
          const v = (e.coarse[i * m + j] - mid) / span;
          ctx.fillStyle = pal.phase(v, 0.92);
          ctx.fillRect(ox + j * cell + 0.5, oy + i * cell + 0.5, cell - 1, cell - 1);
        }
      }
      ctx.strokeStyle = pal.line;
      ctx.lineWidth = 1;
      ctx.strokeRect(ox - 4.5, oy - 4.5, side + 9, side + 9);
      for (let k = 0; k <= m; k += 1) {
        const p = ox + k * cell;
        ctx.beginPath(); ctx.moveTo(p, oy - 4.5); ctx.lineTo(p, oy - 9); ctx.stroke();
        ctx.beginPath(); ctx.moveTo(ox - 4.5, oy + k * cell); ctx.lineTo(ox - 9, oy + k * cell); ctx.stroke();
      }
    },
  }));
  $$("[data-block]").forEach((btn) => {
    btn.addEventListener("click", () => {
      scaleState.b = Number(btn.dataset.block);
      $$("[data-block]").forEach((x) => x.setAttribute("aria-pressed", String(x === btn)));
      paintScale();
      handle.invalidate();
    });
  });
  paintScale();
}

/* ---------- Atlas: the verified instruments as a value field ---------- */

// Bytes are the file sizes on main through pull request 16,
// at merge commit 4f78015e (git cat-file -s). hrefs point
// at that commit, a full SHA, not at a moving branch name.
// Area encodes bytes and nothing else; threads join each family.
export const INSTRUMENTS = [
  { name: "double-slit observer", file: "double_slit_continuum_observer.py", bytes: 56613, audit: "AUDIT-054", family: "exact", href: "https://github.com/Foundation-0/continuum/blob/4f78015ef4c11673b8d98bc3ebf453ca7293054c/expedition-double-slit-continuum/double_slit_continuum_observer.py" },
  { name: "optimal inertia rank", file: "optimal_inertia_rank.py", bytes: 56500, audit: "AUDIT-006R", family: "exact", href: "https://github.com/Foundation-0/continuum/blob/4f78015ef4c11673b8d98bc3ebf453ca7293054c/expedition-synthesis/optimal_inertia_rank.py" },
  { name: "tropical quotient sheaf", file: "tropical_quotient_sheaf_bridge.py", bytes: 49182, audit: "AUDIT-004", family: "exact", href: "https://github.com/Foundation-0/continuum/blob/4f78015ef4c11673b8d98bc3ebf453ca7293054c/expedition-synthesis/tropical_quotient_sheaf_bridge.py" },
  { name: "fold sheaf collapse", file: "fold_sheaf_collapse.py", bytes: 35346, audit: "AUDIT-019", family: "exact", href: "https://github.com/Foundation-0/continuum/blob/4f78015ef4c11673b8d98bc3ebf453ca7293054c/expedition-synthesis/fold_sheaf_collapse.py" },
  { name: "continuum probes audit", file: "audit_continuum_probes.py", bytes: 29603, audit: "AUDIT-007R", family: "sampled", href: "https://github.com/Foundation-0/continuum/blob/4f78015ef4c11673b8d98bc3ebf453ca7293054c/expedition-synthesis/audit_continuum_probes.py" },
  { name: "homotopy Bregman bridge", file: "portal78_homotopy_bregman_bridge.py", bytes: 28952, audit: "AUDIT-008R", family: "exact", href: "https://github.com/Foundation-0/continuum/blob/4f78015ef4c11673b8d98bc3ebf453ca7293054c/expedition-synthesis/portal78_homotopy_bregman_bridge.py" },
  { name: "two-loop omitted variable", file: "two_loop_omitted_variable.py", bytes: 16404, audit: "AUDIT-005", family: "exact", href: "https://github.com/Foundation-0/continuum/blob/4f78015ef4c11673b8d98bc3ebf453ca7293054c/expedition-synthesis/two_loop_omitted_variable.py" },
];

const atlasState = { layout: null, hit: -1 };

function paintAtlasReadout() {
  const el = $("#atlas-readout");
  if (!el) return;
  const it = INSTRUMENTS[atlasState.hit];
  el.textContent = it
    ? `${it.file}  ·  ${it.bytes.toLocaleString("en-GB")} bytes  ·  ${it.audit}  ·  ${it.family === "exact" ? "exact rational core" : "sampled, with null controls"}`
    : "Press a cell. The same instruments are listed as links below.";
}

function initAtlas() {
  const canvas = $("#atlas-stage");
  if (!canvas) return;
  const handle = track(scene(canvas, {
    frame(ctx, { w, h, pal }) {
      ctx.clearRect(0, 0, w, h);
      const items = INSTRUMENTS.map((it) => ({ weight: it.bytes, labelLength: it.name.length }));
      const layout = layoutCells(items, { width: w, height: h });
      atlasState.layout = layout;
      const threads = layerThreads(layout.cells, INSTRUMENTS.map((it) => it.family));
      ctx.lineWidth = 1;
      ctx.setLineDash([3, 4]);
      for (const e of threads) {
        const A = layout.cells[e.a];
        const B = layout.cells[e.b];
        ctx.strokeStyle = pal.voice(INSTRUMENTS[e.a].family === "exact" ? 0 : 1, 0.45);
        ctx.beginPath(); ctx.moveTo(A.x, A.y); ctx.lineTo(B.x, B.y); ctx.stroke();
      }
      ctx.setLineDash([]);
      ctx.font = `500 11px ${MONO}`;
      layout.cells.forEach((c, i) => {
        const it = INSTRUMENTS[i];
        const v = it.family === "exact" ? 0 : 1;
        ctx.fillStyle = pal.voice(v, i === atlasState.hit ? 0.2 : 0.07);
        ctx.fillRect(c.x - c.half, c.y - c.half, c.side, c.side);
        ctx.save();
        if (i === atlasState.hit) { ctx.shadowColor = pal.voice(v, 0.9); ctx.shadowBlur = 16; }
        ctx.strokeStyle = pal.voice(it.family === "exact" ? 0 : 1, i === atlasState.hit ? 1 : 0.8);
        ctx.lineWidth = i === atlasState.hit ? 2.5 : 1.4;
        ctx.strokeRect(c.x - c.half, c.y - c.half, c.side, c.side);
        ctx.restore();
        ctx.fillStyle = pal.ink2 || pal.ink;
        ctx.textAlign = "center";
        ctx.fillText(it.name, c.x, c.y + c.half + 14, Math.max(c.labelW, c.side));
        ctx.textAlign = "start";
      });
    },
  }));
  canvas.addEventListener("pointerdown", (ev) => {
    if (!atlasState.layout) return;
    const r = canvas.getBoundingClientRect();
    atlasState.hit = hitTest(atlasState.layout, ev.clientX - r.left, ev.clientY - r.top);
    paintAtlasReadout();
    handle.invalidate();
  });
  paintAtlasReadout();
}

/* ---------- The title is a thread of the medium ---------- */

// Each letter of the title samples the same standing wave the medium draws
// behind the page, y(x, t) at thread 0, and wears it as font weight on the
// variable serif. The word never changes; only its weight field moves, on
// the medium's own clock (one breath is about half a minute).
const titleState = { spans: [] };

function initTitle() {
  const h1 = $(".opening h1");
  if (!h1 || h1.dataset.split) return;
  const word = h1.textContent.trim();
  h1.dataset.split = "1";
  h1.setAttribute("aria-label", word);
  h1.textContent = "";
  for (const ch of word) {
    const span = document.createElement("span");
    span.className = "glyph";
    span.setAttribute("aria-hidden", "true");
    span.textContent = ch;
    h1.append(span);
    titleState.spans.push(span);
  }
  paintTitle();
}

function paintTitle() {
  const n = titleState.spans.length;
  if (!n) return;
  const m = mediumState();
  const norm = m.amps.reduce((a, b) => a + Math.abs(b), 0) || 1;
  titleState.spans.forEach((span, i) => {
    const y = threadDisplacement((i + 0.5) / n, 0, m.t, m.amps) / norm;
    span.style.fontWeight = String(Math.round(400 + 260 * y));
  });
}

/* ---------- Margin: a homotopy of the page ---------- */

// A closed curve z(θ) = Σ cₖ e^{ikθ} that deforms continuously as you read,
// from each section's form into the next. Every form keeps c₁ = 1 and
// Σ_{k≠1} |cₖ| < 1, and blends are convex, so by Rouché the curve can never
// cross the dashed disc around the origin: its winding number is pinned at
// 1 while length and area move. The readout measures w from the drawn
// points; it does not assert it.
const FORMS = {
  thesis: { 1: [1, 0] },
  frame: { 1: [1, 0], [-1]: [0.42, 0] },
  grammar: { 1: [1, 0], [-5]: [0.22, 0], 7: [0.08, 0] },
  scale: { 1: [1, 0], [-2]: [0.18, 0], 4: [0.09, 0], [-5]: [0.06, 0], 7: [0.045, 0], [-8]: [0.035, 0] },
  atlas: { 1: [1, 0], [-3]: [0.12, 0], 5: [0.045, 0], [-7]: [0.022, 0] },
  record: { 1: [1, 0], [-2]: [0.25, 0], 4: [-0.06, 0] },
  program: { 1: [1, 0], 2: [0.36, 0], 3: [0.12, 0], [-1]: [0.12, 0] },
};
const K = [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8];
const portrait = { s: 0, sections: [] };

export function blendForms(a, b, u) {
  return K.map((k) => {
    const p = a[k] || [0, 0], q = b[k] || [0, 0];
    return [p[0] + (q[0] - p[0]) * u, p[1] + (q[1] - p[1]) * u];
  });
}

/** Sample the curve; returns points plus measured winding, length and area. */
export function traceCurve(coeffs, drift, n = 480) {
  const pts = [];
  for (let j = 0; j < n; j += 1) {
    const th = (j / n) * Math.PI * 2;
    let x = 0, y = 0;
    K.forEach((k, idx) => {
      const [re, im] = coeffs[idx];
      if (!re && !im) return;
      const a = k * th + (k - 1) * drift;
      x += re * Math.cos(a) - im * Math.sin(a);
      y += re * Math.sin(a) + im * Math.cos(a);
    });
    pts.push([x, y]);
  }
  let turn = 0, len = 0, area = 0;
  for (let j = 0; j < n; j += 1) {
    const [x0, y0] = pts[j], [x1, y1] = pts[(j + 1) % n];
    let d = Math.atan2(y1, x1) - Math.atan2(y0, x0);
    if (d > Math.PI) d -= Math.PI * 2;
    if (d < -Math.PI) d += Math.PI * 2;
    turn += d;
    len += Math.hypot(x1 - x0, y1 - y0);
    area += (x0 * y1 - x1 * y0) / 2;
  }
  const rest = coeffs.reduce((acc, [re, im], idx) => (K[idx] === 1 ? acc : acc + Math.hypot(re, im)), 0);
  return { pts, winding: turn / (Math.PI * 2), length: len, area, rest };
}

function readPosition() {
  const secs = portrait.sections;
  if (!secs.length) return;
  const probe = window.scrollY + window.innerHeight * 0.4;
  let i = 0;
  while (i + 1 < secs.length && secs[i + 1].el.offsetTop <= probe) i += 1;
  const top = secs[i].el.offsetTop;
  const next = secs[i + 1] ? secs[i + 1].el.offsetTop : top + secs[i].el.offsetHeight;
  const frac = Math.min(1, Math.max(0, (probe - top) / Math.max(1, next - top)));
  // Hold each section's own form while it is read; deform toward the next near its end.
  const u = Math.min(1, Math.max(0, (frac - 0.55) / 0.45));
  portrait.s = probe < top ? 0 : i + u * u * (3 - 2 * u);
}

function initPortrait() {
  const canvas = $("#portrait-stage");
  const out = $("#portrait-numbers");
  if (!canvas) return;
  portrait.sections = $$("#paper > section").map((el) => ({ el, id: el.id, name: el.dataset.plate || el.id }));
  if (!portrait.sections.length) return;
  let lastText = 0;
  const handle = track(scene(canvas, {
    frame(ctx, { w, h, pal, t }) {
      ctx.clearRect(0, 0, w, h);
      const secs = portrait.sections;
      const i = Math.min(secs.length - 1, Math.floor(portrait.s));
      const j = Math.min(secs.length - 1, i + 1);
      const u = portrait.s - i;
      const coeffs = blendForms(FORMS[secs[i].id] || FORMS.thesis, FORMS[secs[j].id] || FORMS.thesis, u);
      const still = reduced();
      const drift = still ? 0 : t * 0.07;
      const c = traceCurve(coeffs, drift);
      const R = Math.min(w, h) * 0.46 / (1 + c.rest);
      const cx = w / 2, cy = h / 2;
      // Crosshair and the forbidden disc |z| < 1 − Σ|cₖ|.
      ctx.strokeStyle = pal.line;
      ctx.lineWidth = 1;
      ctx.beginPath(); ctx.moveTo(cx - 8, cy); ctx.lineTo(cx + 8, cy); ctx.moveTo(cx, cy - 8); ctx.lineTo(cx, cy + 8); ctx.stroke();
      ctx.setLineDash([2, 3]);
      ctx.beginPath(); ctx.arc(cx, cy, Math.max(2, (1 - c.rest) * R), 0, Math.PI * 2); ctx.stroke();
      ctx.setLineDash([]);
      // The curve.
      ctx.save();
      ctx.shadowColor = pal.crest(0.7);
      ctx.shadowBlur = 10;
      ctx.strokeStyle = pal.crest(0.95);
      ctx.lineWidth = 1.4;
      ctx.beginPath();
      c.pts.forEach(([x, y], k) => { const X = cx + x * R, Y = cy - y * R; if (k) ctx.lineTo(X, Y); else ctx.moveTo(X, Y); });
      ctx.closePath();
      ctx.stroke();
      ctx.restore();
      // Epicycles: the Fourier chain that draws the tracer point.
      const th = still ? 0.6 : (t * 0.35) % (Math.PI * 2);
      let x = 0, y = 0;
      const order = K.map((k, idx) => [k, coeffs[idx]]).filter(([, [re, im]]) => re || im)
        .sort((a, b) => Math.hypot(...b[1]) - Math.hypot(...a[1]));
      ctx.lineWidth = 0.8;
      for (const [k, [re, im]] of order) {
        const r = Math.hypot(re, im);
        if (r < 1e-3) continue;
        ctx.strokeStyle = pal.voice(2, 0.28);
        ctx.beginPath(); ctx.arc(cx + x * R, cy - y * R, r * R, 0, Math.PI * 2); ctx.stroke();
        const a = k * th + (k - 1) * drift;
        const nx = x + re * Math.cos(a) - im * Math.sin(a);
        const ny = y + re * Math.sin(a) + im * Math.cos(a);
        ctx.strokeStyle = pal.voice(2, 0.55);
        ctx.beginPath(); ctx.moveTo(cx + x * R, cy - y * R); ctx.lineTo(cx + nx * R, cy - ny * R); ctx.stroke();
        x = nx; y = ny;
      }
      ctx.fillStyle = pal.voice(1, 1);
      ctx.beginPath(); ctx.arc(cx + x * R, cy - y * R, 3, 0, Math.PI * 2); ctx.fill();
      const now = performance.now();
      if (out && (still || now - lastText > 120)) {
        lastText = now;
        const from = `§${String(i + 1).padStart(2, "0")} ${secs[i].name}`;
        const to = j !== i && u > 0.005 ? `→ §${String(j + 1).padStart(2, "0")}` : "";
        out.textContent =
          `${from} ${to}\n` +
          `winding  w = ${c.winding.toFixed(3)}   fixed\n` +
          `length   L = ${c.length.toFixed(3)}   moves\n` +
          `area     A = ${c.area.toFixed(3)}   moves\n` +
          `Σ|cₖ|/|c₁| = ${c.rest.toFixed(3)} < 1`;
      }
    },
  }));
  const update = () => { readPosition(); handle.invalidate(); };
  window.addEventListener("scroll", update, { passive: true });
  window.addEventListener("resize", update);
  update();
}

/* ---------- Reading: the article answers how it is read (Eido D6) ---------- */

// Condensing is opt-in here. Eido starts it live, rewriting unread prose
// as soon as it senses skimming; on a research page that is the reader's
// call, so a first visit starts with it off and the panel docked. One
// press on the dock and a level turns it on; the choice is then kept.
const CONDENSE_KEY = "continuum-condense";

function condenseOptIn() {
  try {
    if (new URLSearchParams(location.search).has("condense")) return;
    if (localStorage.getItem(`${CONDENSE_KEY}-seen`)) return;
    localStorage.setItem(`${CONDENSE_KEY}-seen`, "1");
    localStorage.setItem(`${CONDENSE_KEY}-off`, "1");
    localStorage.setItem(`${CONDENSE_KEY}-min`, "1");
  } catch { /* storage unavailable: Eido's defaults apply */ }
}

function initReading() {
  loadCondensed("condensed.json").then((data) => {
    if (!data) return setupReadingWeave({ motion: false, panel: false });
    condenseOptIn();
    const reading = setupReadingWeave({ motion: false, panel: false });
    if (reading) setupCondense(data, reading, { noun: "page", storage: CONDENSE_KEY });
    return undefined;
  }).catch(() => setupReadingWeave({ motion: false, panel: false }));
}

/* ---------- Boot ---------- */

initTitle();
initFrame();
initQuotient();
initSlits();
initScale();
initAtlas();
initPortrait();
initReading();
paintMedium();
// Canvases drew with fallback fonts if the vendored ones were still loading.
document.fonts?.ready.then(() => scenes.forEach((h) => h.invalidate()));
onPalette(() => scenes.forEach((h) => h.invalidate()));
if (!reduced()) {
  let lastPaint = 0;
  onFrame((now) => {
    if (now - lastPaint > 500) { lastPaint = now; paintMedium(); }
    paintTitle();
  });
}

