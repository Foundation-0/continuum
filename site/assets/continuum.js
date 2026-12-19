// The continuum page, on the continuum engine (engine.js, field.js).
//
//   field     one function phi(x, y; s) behind the page; s is how far you
//             have read, and the field deforms through one physical
//             picture per section (PHASES below) without a single cut.
//   rail      the navigation is the path of the argument, with a marker
//             that slides along it continuously as s changes.
//   margin    a caption for what the field is doing, and a Fourier curve
//             that deforms with s while its measured winding number
//             stays pinned at 1.
//   title     each letter's weight is a sample of a standing wave.
//   net       a signal read by a net you can coarsen and shift: samples
//             move, recovered amplitudes do not, until the net aliases.
//   quotient  four points under a projective probe: coordinates move,
//             the cross-ratio does not.
//   slits     two-slit probe coupling and the Sorkin triple-slit test.
//   scale     block averaging with the commutation defect printed.
//   atlas     the audited instruments as a treemap: area is bytes.
//
// The mathematics is in continuum-math.js and is tested in Node.

import { scene, onFrame, onPalette, palette, reduced, kick, place, onPlace, trackSections, initTheme } from "./engine.js";
import { initField } from "./field.js";
import {
  PROBE_POINTS, crossRatio, mobius,
  visibility, sorkin, twoSlitIntensity, screenU, SLITS,
  FIELD, emergence,
  SIGNAL, NYQUIST_N, signalAt, sampleNet, netSpectrum, aliasOf,
  squarify, FORMS, blendForms, traceCurve,
} from "./continuum-math.js";

const $ = (sel, el = document) => el.querySelector(sel);
const $$ = (sel, el = document) => [...el.querySelectorAll(sel)];
const MONO = '"JetBrains Mono Variable", ui-monospace, "SF Mono", Menlo, monospace';
const fmt = (v, d = 4) => (Math.abs(v) !== 0 && Math.abs(v) < 1e-3 ? v.toExponential(2) : v.toFixed(d));

/* ---------- The field's seven pictures ---------- */

export const PHASES = [
  { id: "thesis", name: "Chladni plate", f: "cos 3πx cos 5πy − cos 5πx cos 3πy",
    note: "Two vibration modes of a square plate. Sand gathers on the bright nodal lines, the only places the plate never moves." },
  { id: "frame", name: "Plate through a probe", f: "f₀(φ(p)),  φ(p) = (Ap + b)/(c·p + 1)",
    note: "The same plate seen through a wandering projective probe. Every coordinate moves; which nodal lines meet which does not." },
  { id: "grammar", name: "Three-source interference", f: "Σⱼ cos(k|p − sⱼ| − ωt)",
    note: "Three coherent sources. Almost everything cancels; the fringes are what refuses to." },
  { id: "scale", name: "Block average", f: "π_b f₂,  b breathing",
    note: "The fringes coarse-grained in blocks that grow and shrink. Short waves die first; long ones survive the zoom." },
  { id: "atlas", name: "Quasicrystal", f: "Σ₀⁴ cos(k p·e₍₇₂°ⱼ₎ ± ωt)",
    note: "Five plane waves 72° apart. Ordered everywhere, periodic nowhere: a structure no single cell can tile." },
  { id: "record", name: "Fork grating", f: "cos(kx + Σ qⱼ arg(p − vⱼ)),  qⱼ = ±1",
    note: "A grating carrying four phase vortices. Each fork has winding ±1, a fact no smooth twist of the field can erase." },
  { id: "program", name: "Spiral waves", f: "cos(k r ± θ − ωt)",
    note: "Two kinematic spirals, the shape an excitable medium such as a Belousov–Zhabotinsky dish draws as it turns." },
];

/* ---------- Title: a standing wave worn as weight ---------- */

const title = { spans: [], t: 0 };
const TITLE_MODES = [[1, 1, 0.031, 0.2], [2, 0.5, 0.062, 1.4], [3, 0.33, 0.093, 2.6], [5, 0.2, 0.155, 0.7]];

function titleWave(u, t) {
  let y = 0, n = 0;
  for (const [k, a, f, ph] of TITLE_MODES) { y += a * Math.sin(k * Math.PI * u) * Math.cos(2 * Math.PI * f * t + ph); n += a; }
  return y / n;
}

function initTitle() {
  const h1 = $(".opening h1");
  if (!h1) return;
  const word = h1.textContent.trim();
  h1.setAttribute("aria-label", word);
  h1.textContent = "";
  for (const ch of word) {
    const span = document.createElement("span");
    span.setAttribute("aria-hidden", "true");
    span.textContent = ch;
    h1.append(span);
    title.spans.push(span);
  }
  paintTitle();
}

function paintTitle() {
  const n = title.spans.length;
  title.spans.forEach((span, i) => {
    span.style.fontWeight = String(Math.round(400 + 300 * titleWave((i + 0.5) / n, title.t)));
  });
}

/* ---------- Rail, margin and hero: everything that reads s ---------- */

function initRail() {
  const marker = $(".rail .marker");
  const out = $(".rail .s-read");
  const links = $$(".rail .track a");
  const n = links.length;
  onPlace((pl) => {
    if (marker) marker.style.setProperty("--s", ((pl.s + 0.5) / n).toFixed(4));
    if (out) out.textContent = `s = ${pl.s.toFixed(2)}`;
    const cur = Math.round(pl.s);
    links.forEach((a, k) => { if (k === cur) a.setAttribute("aria-current", "location"); else a.removeAttribute("aria-current"); });
  });
}

function phaseText(pl) {
  const a = PHASES[pl.i], b = PHASES[pl.j];
  const blending = pl.j !== pl.i && pl.u > 0.005;
  return { a, b, blending };
}

function initHero() {
  const el = $("#field-eq");
  const note = $("#field-note");
  const names = $$("#field-name, #field-name-m");
  let lastI = -1, lastBlend = null;
  const paint = () => {
    const pl = place;
    const { a, b, blending } = phaseText(pl);
    if (el) {
      el.textContent = blending
        ? `φ(x, y; s) = (1 − u)·f${sub(pl.i)} + u·f${sub(pl.j)}     s = ${pl.s.toFixed(3)}   u = ${pl.u.toFixed(3)}\n` +
          `f${sub(pl.i)}  ${a.f}\nf${sub(pl.j)}  ${b.f}`
        : `φ(x, y; s) = f${sub(pl.i)}(x, y, t)     s = ${pl.s.toFixed(3)}\n` +
          `f${sub(pl.i)}  ${a.f}\n${probeLine()}`;
    }
    if (pl.i !== lastI || blending !== lastBlend) {
      lastI = pl.i; lastBlend = blending;
      for (const n of names) {
        n.textContent = a.name;
        if (blending) {
          const arrow = document.createElement("span");
          arrow.className = "arrow";
          arrow.textContent = " → ";
          n.append(arrow, b.name);
        }
      }
      if (note) note.textContent = blending ? `Every frame on the way is a valid field; the page never cuts. Next: ${b.note}` : a.note;
    }
  };
  onPlace(paint);
  setInterval(() => { if (!reduced()) paint(); }, 250);
}

let fieldHandle = null;
const sub = (k) => "₀₁₂₃₄₅₆₇₈₉"[k];
const probeLine = () => {
  const k = fieldHandle ? fieldHandle.probeStrength() : 0;
  return k > 0.05 ? `probe on · contour net ×${(1 + 2 * k).toFixed(2)} near the pointer · φ = 0 unchanged` : "probe off · a pointer over the field refines its net";
};

function initMargin() {
  const canvas = $("#portrait-stage");
  const out = $("#portrait-numbers");
  if (!canvas) return;
  const names = place.sections.map((el) => el.dataset.plate || el.id);
  let lastText = 0;
  const h = scene(canvas, (ctx, { w, h: H, pal, t }) => {
    ctx.clearRect(0, 0, w, H);
    const pl = place;
    const ids = place.sections.map((el) => el.id);
    const coeffs = blendForms(FORMS[ids[pl.i]] || FORMS.thesis, FORMS[ids[pl.j]] || FORMS.thesis, pl.u);
    const still = reduced();
    const drift = still ? 0 : t * 0.07;
    const c = traceCurve(coeffs, drift);
    const R = Math.min(w, H) * 0.46 / (1 + c.rest);
    const cx = w / 2, cy = H / 2;
    ctx.strokeStyle = pal.line;
    ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(cx - 8, cy); ctx.lineTo(cx + 8, cy); ctx.moveTo(cx, cy - 8); ctx.lineTo(cx, cy + 8); ctx.stroke();
    ctx.setLineDash([2, 3]);
    ctx.beginPath(); ctx.arc(cx, cy, Math.max(2, (1 - c.rest) * R), 0, Math.PI * 2); ctx.stroke();
    ctx.setLineDash([]);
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
    // The Fourier chain that draws the tracer point.
    const th = still ? 0.6 : (t * 0.35) % (Math.PI * 2);
    let x = 0, y = 0;
    const HK = [-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8];
    const order = HK.map((k, idx) => [k, coeffs[idx]]).filter(([, [re, im]]) => Math.hypot(re, im) > 1e-3)
      .sort((p, q) => Math.hypot(...q[1]) - Math.hypot(...p[1]));
    ctx.lineWidth = 0.8;
    for (const [k, [re, im]] of order) {
      const r = Math.hypot(re, im);
      ctx.strokeStyle = pal.node(0.3);
      ctx.beginPath(); ctx.arc(cx + x * R, cy - y * R, r * R, 0, Math.PI * 2); ctx.stroke();
      const a = k * th + (k - 1) * drift;
      const nx = x + re * Math.cos(a) - im * Math.sin(a);
      const ny = y + re * Math.sin(a) + im * Math.cos(a);
      ctx.strokeStyle = pal.node(0.6);
      ctx.beginPath(); ctx.moveTo(cx + x * R, cy - y * R); ctx.lineTo(cx + nx * R, cy - ny * R); ctx.stroke();
      x = nx; y = ny;
    }
    ctx.fillStyle = pal.trough(1);
    ctx.beginPath(); ctx.arc(cx + x * R, cy - y * R, 3, 0, Math.PI * 2); ctx.fill();
    const now = performance.now();
    if (out && (still || now - lastText > 120)) {
      lastText = now;
      const to = pl.j !== pl.i && pl.u > 0.005 ? ` → §${String(pl.j + 1).padStart(2, "0")}` : "";
      out.textContent =
        `§${String(pl.i + 1).padStart(2, "0")} ${names[pl.i]}${to}\n` +
        `winding  w = ${c.winding.toFixed(3)}   fixed\n` +
        `length   L = ${c.length.toFixed(3)}   moves\n` +
        `area     A = ${c.area.toFixed(3)}   moves\n` +
        `Σ|cₖ|/|c₁| = ${c.rest.toFixed(3)} < 1`;
    }
  });
  onPlace(() => h.invalidate());
}

/* ---------- 1 · Change of net ---------- */

const net = { N: 24, delta: 0.25 };

function paintNet() {
  const el = $("#net-numbers");
  if (!el) return;
  const { ys } = sampleNet(net.N, net.delta);
  const spec = netSpectrum(ys);
  const got = SIGNAL.map(({ k }) => (k < spec.length ? spec[k] : NaN));
  const head = ys.slice(0, 6).map((v) => v.toFixed(3).padStart(7)).join(" ");
  const safe = net.N > NYQUIST_N;
  const folded = SIGNAL.filter(({ k }) => aliasOf(k, net.N) !== k);
  el.textContent =
    `net  N = ${String(net.N).padStart(2)}   δ = ${net.delta.toFixed(2)}   samples ${head} …\n` +
    `true      a(k = 1, 3, 7) = ${SIGNAL.map((c) => c.a.toFixed(4)).join("  ")}\n` +
    `recovered a(k = 1, 3, 7) = ${got.map((v) => (Number.isFinite(v) ? v.toFixed(4) : "  —   ")).join("  ")}   ` +
    (safe ? `exact: N > ${NYQUIST_N}` : `aliased: ${folded.map(({ k }) => `${k} → ${aliasOf(k, net.N)}`).join(", ")}`);
}

function initNet() {
  const canvas = $("#net-stage");
  if (!canvas) return;
  const h = scene(canvas, (ctx, { w, h: H, pal, t }) => {
    ctx.clearRect(0, 0, w, H);
    const split = w > 560 ? w * 0.68 : w;
    const plotH = w > 560 ? H : H * 0.62;
    const L = 8, R = split - 16, T = 22, B = plotH - 22;
    const mid = (T + B) / 2, amp = (B - T) / 2 / 2.05;
    const X = (x) => L + x * (R - L);
    const Y = (v) => mid - v * amp;
    ctx.strokeStyle = pal.line;
    ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(L, mid); ctx.lineTo(R, mid); ctx.stroke();
    // The continuum: drawn in as the figure arrives.
    const grow = reduced() ? 1 : Math.min(1, t / 1.4);
    ctx.save();
    ctx.shadowColor = pal.crest(0.7);
    ctx.shadowBlur = 8;
    ctx.strokeStyle = pal.crest(0.9);
    ctx.lineWidth = 1.5;
    ctx.beginPath();
    for (let k = 0; k <= 600 * grow; k += 1) { const x = k / 600; const yy = Y(signalAt(x)); if (k) ctx.lineTo(X(x), yy); else ctx.moveTo(X(x), yy); }
    ctx.stroke();
    ctx.restore();
    // The net: where it looks, and what it sees.
    const { xs, ys } = sampleNet(net.N, net.delta);
    const safe = net.N > NYQUIST_N;
    xs.forEach((x, j) => {
      ctx.strokeStyle = pal.node(0.28);
      ctx.beginPath(); ctx.moveTo(X(x), T - 6); ctx.lineTo(X(x), B + 6); ctx.stroke();
      ctx.fillStyle = safe ? pal.node(1) : pal.trough(1);
      ctx.beginPath(); ctx.arc(X(x), Y(ys[j]), 3.2, 0, Math.PI * 2); ctx.fill();
    });
    // What the net would reconstruct: the lowest-frequency curve through its samples.
    const spec = netSpectrum(ys);
    if (!safe) {
      ctx.strokeStyle = pal.trough(0.75);
      ctx.setLineDash([4, 3]);
      ctx.lineWidth = 1.2;
      ctx.beginPath();
      for (let k = 0; k <= 600; k += 1) {
        const x = k / 600;
        let v = 0;
        // Band-limited interpolation through the samples (trigonometric, period 1).
        const Nn = ys.length;
        for (let m = 0; m <= Math.floor(Nn / 2); m += 1) {
          let re = 0, im = 0;
          for (let j = 0; j < Nn; j += 1) { const a = (-2 * Math.PI * m * j) / Nn; re += ys[j] * Math.cos(a); im += ys[j] * Math.sin(a); }
          const scale = (m === 0 || 2 * m === Nn ? 1 : 2) / Nn;
          // The sample at j sits at (j + delta) / N: undo the offset in the phase.
          const ph = 2 * Math.PI * m * (x * Nn - net.delta) / Nn;
          v += scale * (re * Math.cos(ph) - im * Math.sin(ph));
        }
        if (k) ctx.lineTo(X(x), Y(v)); else ctx.moveTo(X(x), Y(v));
      }
      ctx.stroke();
      ctx.setLineDash([]);
    }
    ctx.font = `500 10px ${MONO}`;
    ctx.fillStyle = pal.muted;
    ctx.fillText(safe ? "— SIGNAL   ● WHAT THE NET READS" : "— SIGNAL   ● NET   - - WHAT THE NET BELIEVES", L, 12);
    // The spectrum the net recovers, against the truth.
    const sx0 = w > 560 ? split + 8 : L, sx1 = w - 8;
    const sy0 = w > 560 ? T : plotH + 16, sy1 = w > 560 ? B : H - 18;
    const bins = 12;
    const bw = (sx1 - sx0) / bins;
    const BY = (v) => sy1 - (v / 1.05) * (sy1 - sy0 - 12);
    ctx.strokeStyle = pal.line;
    ctx.beginPath(); ctx.moveTo(sx0, sy1); ctx.lineTo(sx1, sy1); ctx.stroke();
    for (let m = 1; m <= bins; m += 1) {
      const x = sx0 + (m - 0.5) * bw;
      const v = m < spec.length ? spec[m] : 0;
      const truth = SIGNAL.find((c) => c.k === m)?.a ?? 0;
      if (v > 1e-6) {
        const ok = Math.abs(v - truth) < 1e-6;
        ctx.fillStyle = ok ? pal.crest(0.75) : pal.trough(0.8);
        ctx.fillRect(x - bw * 0.28, BY(v), bw * 0.56, sy1 - BY(v));
      }
      if (truth) {
        ctx.strokeStyle = pal.ink2;
        ctx.strokeRect(x - bw * 0.36, BY(truth) - 1, bw * 0.72, 2);
      }
      if (m >= spec.length) { ctx.fillStyle = pal.faint; ctx.fillRect(x - bw * 0.4, sy0 + 10, bw * 0.8, sy1 - sy0 - 10); }
      ctx.fillStyle = pal.muted;
      ctx.textAlign = "center";
      ctx.fillText(String(m), x, sy1 + 12);
      ctx.textAlign = "start";
    }
    ctx.fillStyle = pal.muted;
    ctx.fillText("|a(k)| RECOVERED  ▭ TRUE", sx0, sy0 - 6 > 8 ? sy0 - 6 : 12);
  });
  const bind = (id, key, f) => {
    const input = $(id);
    if (!input) return;
    input.addEventListener("input", () => {
      net[key] = Number(input.value);
      const out = $(`${id}-out`);
      if (out) out.textContent = f(net[key]);
      paintNet();
      h.invalidate();
    });
  };
  bind("#net-n", "N", (v) => String(v));
  bind("#net-delta", "delta", (v) => v.toFixed(2));
  paintNet();
}

/* ---------- 2 · Quotient out the observer: the cross-ratio ---------- */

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
  const handle = scene(canvas, {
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
  });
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

/* ---------- 3 · Subtractive selection: slits and the Sorkin test ---------- */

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
  const handle = scene(canvas, {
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
  });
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

/* ---------- 4 · The vertical axis: coarse-graining ---------- */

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
  const handle = scene(canvas, {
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
  });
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

/* ---------- 5 · Atlas: the audited instruments, area is bytes ---------- */

// Bytes are the file sizes on main through pull request 16,
// at merge commit 4f78015e (git cat-file -s). hrefs point
// at that commit, a full SHA, not at a moving branch name.
// Area encodes bytes and nothing else (a squarified treemap); threads
// join each family.
export const INSTRUMENTS = [
  { name: "double-slit observer", file: "double_slit_continuum_observer.py", bytes: 56613, audit: "AUDIT-054", family: "exact", href: "https://github.com/Foundation-0/continuum/blob/4f78015ef4c11673b8d98bc3ebf453ca7293054c/expedition-double-slit-continuum/double_slit_continuum_observer.py" },
  { name: "optimal inertia rank", file: "optimal_inertia_rank.py", bytes: 56500, audit: "AUDIT-006R", family: "exact", href: "https://github.com/Foundation-0/continuum/blob/4f78015ef4c11673b8d98bc3ebf453ca7293054c/expedition-synthesis/optimal_inertia_rank.py" },
  { name: "tropical quotient sheaf", file: "tropical_quotient_sheaf_bridge.py", bytes: 49182, audit: "AUDIT-004", family: "exact", href: "https://github.com/Foundation-0/continuum/blob/4f78015ef4c11673b8d98bc3ebf453ca7293054c/expedition-synthesis/tropical_quotient_sheaf_bridge.py" },
  { name: "fold sheaf collapse", file: "fold_sheaf_collapse.py", bytes: 35346, audit: "AUDIT-019", family: "exact", href: "https://github.com/Foundation-0/continuum/blob/4f78015ef4c11673b8d98bc3ebf453ca7293054c/expedition-synthesis/fold_sheaf_collapse.py" },
  { name: "continuum probes audit", file: "audit_continuum_probes.py", bytes: 29603, audit: "AUDIT-007R", family: "sampled", href: "https://github.com/Foundation-0/continuum/blob/4f78015ef4c11673b8d98bc3ebf453ca7293054c/expedition-synthesis/audit_continuum_probes.py" },
  { name: "homotopy Bregman bridge", file: "portal78_homotopy_bregman_bridge.py", bytes: 28952, audit: "AUDIT-008R", family: "exact", href: "https://github.com/Foundation-0/continuum/blob/4f78015ef4c11673b8d98bc3ebf453ca7293054c/expedition-synthesis/portal78_homotopy_bregman_bridge.py" },
  { name: "two-loop omitted variable", file: "two_loop_omitted_variable.py", bytes: 16404, audit: "AUDIT-005", family: "exact", href: "https://github.com/Foundation-0/continuum/blob/4f78015ef4c11673b8d98bc3ebf453ca7293054c/expedition-synthesis/two_loop_omitted_variable.py" },
];

const atlasState = { cells: null, hit: -1, hover: -1 };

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
  const GAP = 5;
  const handle = scene(canvas, (ctx, { w, h, pal, t }) => {
    ctx.clearRect(0, 0, w, h);
    const rects = squarify(INSTRUMENTS.map((it) => it.bytes), w, h);
    atlasState.cells = rects;
    const grow = reduced() ? 1 : Math.min(1, t / 1.2);
    const centre = (r) => [r.x + r.w / 2, r.y + r.h / 2];
    // Threads join each family in order of size.
    ctx.setLineDash([3, 4]);
    ctx.lineWidth = 1;
    for (const fam of ["exact", "sampled"]) {
      const idx = INSTRUMENTS.map((it, i) => (it.family === fam ? i : -1)).filter((i) => i >= 0);
      ctx.strokeStyle = pal.voice(fam === "exact" ? 0 : 1, 0.4);
      ctx.beginPath();
      idx.forEach((i, k) => { const [x, y] = centre(rects[i]); if (k) ctx.lineTo(x, y); else ctx.moveTo(x, y); });
      ctx.stroke();
    }
    ctx.setLineDash([]);
    rects.forEach((r, i) => {
      const it = INSTRUMENTS[i];
      const v = it.family === "exact" ? 0 : 1;
      const on = i === atlasState.hit, hov = i === atlasState.hover;
      // Cells grow from their centres as the figure arrives.
      const k = Math.min(1, Math.max(0, grow * 1.6 - i * 0.08));
      const cw = (r.w - GAP) * k, ch = (r.h - GAP) * k;
      const x = r.x + (r.w - cw) / 2, y = r.y + (r.h - ch) / 2;
      ctx.fillStyle = pal.voice(v, on ? 0.22 : hov ? 0.14 : 0.07);
      ctx.fillRect(x, y, cw, ch);
      ctx.save();
      if (on) { ctx.shadowColor = pal.voice(v, 0.9); ctx.shadowBlur = 16; }
      ctx.strokeStyle = pal.voice(v, on ? 1 : 0.7);
      ctx.lineWidth = on ? 2 : 1;
      ctx.strokeRect(x + 0.5, y + 0.5, cw - 1, ch - 1);
      ctx.restore();
      if (k < 1) return;
      // A tiny bar of bytes along the bottom: the same number, read as length.
      ctx.fillStyle = pal.voice(v, 0.55);
      ctx.fillRect(x + 8, y + ch - 10, (cw - 16) * (it.bytes / INSTRUMENTS[0].bytes), 2);
      ctx.fillStyle = pal.ink2;
      ctx.font = `600 11px ${MONO}`;
      if (cw > 90 && ch > 44) {
        ctx.fillText(it.name, x + 8, y + 18, cw - 16);
        ctx.fillStyle = pal.muted;
        ctx.font = `500 10px ${MONO}`;
        ctx.fillText(`${it.audit} · ${(it.bytes / 1000).toFixed(1)} kB`, x + 8, y + 33, cw - 16);
      } else if (cw > 40 && ch > 22) {
        ctx.fillText(it.audit, x + 6, y + 16, cw - 12);
      }
    });
  });
  const at = (ev) => {
    if (!atlasState.cells) return -1;
    const r = canvas.getBoundingClientRect();
    const x = ev.clientX - r.left, y = ev.clientY - r.top;
    return atlasState.cells.findIndex((c) => x >= c.x && x < c.x + c.w && y >= c.y && y < c.y + c.h);
  };
  canvas.addEventListener("pointerdown", (ev) => { atlasState.hit = at(ev); paintAtlasReadout(); handle.invalidate(); });
  canvas.addEventListener("pointermove", (ev) => {
    const k = at(ev);
    if (k !== atlasState.hover) { atlasState.hover = k; canvas.style.cursor = k >= 0 ? "pointer" : "default"; handle.invalidate(); }
  });
  canvas.addEventListener("pointerleave", () => { atlasState.hover = -1; handle.invalidate(); });
  paintAtlasReadout();
}

/* ---------- Boot ---------- */

initTheme($("[data-theme-toggle]"));
trackSections("#paper > section");
const fieldCanvas = $("canvas.field");
if (fieldCanvas) fieldHandle = initField(fieldCanvas, { getPlace: () => place, palette, reduced, onFrame, onPalette, kick });
initTitle();
initRail();
initHero();
initMargin();
initNet();
initQuotient();
initSlits();
initScale();
initAtlas();
onFrame((now, dt) => {
  if (reduced()) return;
  title.t += dt;
  paintTitle();
});
