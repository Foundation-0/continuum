// One piece of work -> HTML text. Used twice: by the atlas in the browser, and
// by the build to write everything as one plain page. No DOM, no dependencies.
export const REPO = "https://github.com/Foundation-0/continuum";
export const GRADES = {
  proved: ["Proved in Lean", "Every step of the main statements was checked by Lean, a program that accepts nothing on trust."],
  exact: ["Exact arithmetic", "Computed with whole numbers and fractions, or with intervals that are guaranteed to hold the answer."],
  measured: ["Measured", "Seen in simulations or data. Repeatable, and not a proof."],
  proposed: ["Proposed", "An idea or a reading. Nothing here claims to have shown it."],
  falsified: ["Refuted", "Tested, and it failed. The failure is the result."],
};

const esc = (s) => String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
// Raised and lowered characters in formulas: x^2, x^{t+1}, a_i, a_{ij}. A leading backslash or a plain word keeps its underscore.
export const math = (s) => esc(s)
  .replace(/\^\{([^{}]+)\}/g, "<sup>$1</sup>").replace(/\^\(([^()]+)\)/g, "<sup>$1</sup>").replace(/\^([−-]?[\p{L}\d]+|[*†+])/gu, "<sup>$1</sup>")
  .replace(/(?<![\p{L}\d]{3})_\{([^{}]+)\}/gu, "<sub>$1</sub>").replace(/(?<=(?:^|[^\p{L}\d_])[\p{L}])_([\p{L}\d]+)(?![\p{L}\d_])/gu, "<sub>$1</sub>");

// Where a work lives. A work that arrives through a pull request is linked to
// that request until its files are on main; the build marks it `landed` then.
export const waiting = (w) => Boolean(w.pr) && !w.landed;
export function sourceOf(w) {
  if (waiting(w)) return { href: `${REPO}/pull/${w.pr}`, label: `Read it in pull request ${w.pr}`, note: "This work is still in review. Its files join the main collection when the request is accepted." };
  return { href: `${REPO}/${/\.\w+$/.test(w.path) ? "blob" : "tree"}/main/${w.path}`, label: "Read the source, proofs and data", note: "" };
}

export const gradeTag = (w) => `<span class="grade" data-g="${w.grade}">${GRADES[w.grade][0]}</span>`;

export function rowHTML(w, href = `#${w.id}`) {
  return `<li class="row" data-id="${w.id}"><a href="${href}"><b>${esc(w.title)}</b></a><span>${math(w.hook)}</span>${gradeTag(w)}</li>`;
}

export function listHTML(works, themes, href) {
  return Object.entries(themes).map(([key, t]) => {
    const own = works.filter((w) => w.theme === key);
    return own.length ? `<section class="shelf" data-theme="${key}"><h2>${esc(t.name)}</h2><p class="about">${esc(t.about)}</p><ul class="rows">${own.map((w) => rowHTML(w, href?.(w))).join("")}</ul></section>` : "";
  }).join("\n");
}

const list = (items) => `<ul>${items.map((x) => `<li>${math(x)}</li>`).join("")}</ul>`;

export function articleHTML(w, { works, themes, bench = false, level = 1, href = (x) => `#${x.id}` }) {
  const at = new Map(works.map((x) => [x.id, x])), src = sourceOf(w), t = themes[w.theme], h = `h${level + 1}`;
  const related = (w.related || []).map((id) => at.get(id)).filter(Boolean);
  const facts = [];
  if (w.lean) facts.push(`<div><dt>Statements checked by Lean</dt><dd>${w.lean.toLocaleString("en")}</dd></div>`);
  if (w.lean && w.axioms) facts.push(`<div><dt>Axioms used</dt><dd>${esc(w.axioms)}</dd></div>`);
  if (w.ci) facts.push(`<div><dt>Rechecked</dt><dd>automatically, when it changes</dd></div>`);
  return `<article class="work"${level > 1 ? ` id="${w.id}"` : ""}>
<header><p class="where">${esc(t.name)}</p><h${level} tabindex="-1">${esc(w.title)}</h${level}><p class="hook">${math(w.hook)}</p></header>
${bench ? '<div class="bench" data-bench></div>' : ""}
<div class="cols"><div class="main">
<${h}>From the beginning</${h}><p class="first">${math(w.first)}</p>
<${h}>What was found</${h}><p>${math(w.result)}</p>
<${h}>${w.grade === "proved" ? "The theorems" : "The key statements"}</${h}>
<ol class="theorems">${w.theorems.map((q) => `<li><p class="plain">${math(q.plain)}</p><p class="math">${math(q.math)}</p><p class="name">${esc(q.name)}</p></li>`).join("")}</ol>
</div><aside>
<p class="verdict">${gradeTag(w)}</p><p class="meaning">${esc(GRADES[w.grade][1])}</p>
${facts.length ? `<dl class="facts">${facts.join("")}</dl>` : ""}
<p class="formal">Formal title: ${esc(w.formal)}</p>
<p><a class="go" href="${src.href}">${src.label}</a></p>${src.note ? `<p class="meaning">${src.note}</p>` : ""}
${w.limits?.length ? `<${h}>What it does not say</${h}>${list(w.limits)}` : ""}
${w.falsified?.length ? `<${h}>What turned out to be wrong</${h}>${list(w.falsified)}` : ""}
</aside></div>
${related.length ? `<${h}>Related work</${h}><ul class="rows">${related.map((x) => rowHTML(x, href(x))).join("")}</ul>` : ""}
</article>`;
}
