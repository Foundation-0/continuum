// Controls and readings, shared by the benches and the worlds. A definition
// lists its controls; the panel keeps state `s`, the inputs and the page in step.
export const el = (tag, props = {}, ...kids) => { const n = Object.assign(document.createElement(tag), props); n.append(...kids); return n; };

export function buildControls(def, s, form, poke) {
  const inputs = {};
  s.set = (id, v) => { s[id] = v; inputs[id]?.(v); poke(); }; s.redraw = poke;
  for (const c of def.controls || []) {
    if (c.type === "button") { const b = el("button", { type: "button", className: "chip", textContent: c.label, onclick: () => { c.act(s); poke(); } }); form.append(b); continue; }
    s[c.id] = c.value;
    if (c.type === "toggle") {
      const b = el("button", { type: "button", className: "chip", textContent: c.label, onclick: () => { s.set(c.id, !s[c.id]); c.act?.(s); } });
      inputs[c.id] = (v) => b.setAttribute("aria-pressed", String(!!v)); inputs[c.id](c.value); form.append(b);
    } else if (c.type === "choice") {
      const row = el("div", { className: "choice" }); row.setAttribute("role", "group"); row.setAttribute("aria-label", c.label);
      const bs = c.options.map(([v, t]) => { const b = el("button", { type: "button", className: "chip", textContent: t, onclick: () => { s.set(c.id, v); c.act?.(s); } }); row.append(b); return [v, b]; });
      inputs[c.id] = (v) => bs.forEach(([o, b]) => b.setAttribute("aria-pressed", String(o === v))); inputs[c.id](c.value); form.append(row);
    } else {
      const out = el("output"), r = el("input", { type: "range", min: c.min, max: c.max, step: c.step ?? "any", value: c.value }), fmt = c.fmt || ((v) => String(+v.toFixed(3)));
      inputs[c.id] = (v) => { r.value = v; out.textContent = fmt(v); r.style.setProperty("--at", `${((v - c.min) / (c.max - c.min)) * 100}%`); }; inputs[c.id](c.value);
      r.addEventListener("input", () => { s.set(c.id, +r.value); c.act?.(s); }); form.append(el("label", { className: "slider" }, el("span", { textContent: c.label }), out, r));
    }
  }
}

// "2^-27" is set as a true superscript.
const setValue = (n, v) => { if (n.dataset.v === v) return; n.dataset.v = v; n.replaceChildren(...v.split(/\^([-−]?\d+)/).map((t, i) => (i % 2 ? el("sup", { textContent: t }) : t))); };

// Live readings [[name, value, mark?], ...] and one live sentence.
export function buildReadings(readings, say) {
  let lastSay = "", sayAt = 0;
  return (rows, line, now) => {
    if (readings.childElementCount !== rows.length) readings.replaceChildren(...rows.map(() => el("div", {}, el("dt"), el("dd"))));
    rows.forEach(([k, raw, mark], i) => { const d = readings.children[i]; if (d.firstChild.textContent !== k) d.firstChild.textContent = k; setValue(d.lastChild, String(raw)); d.dataset.mark = mark || ""; });
    if (line === lastSay) return true;
    if (now - sayAt < 250) return false;
    say.textContent = lastSay = line; sayAt = now; return true;
  };
}
