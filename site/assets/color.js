// Colour on this site means phase: position around a cycle, nothing else.
// Four anchors, met in order and then back to the first.
const ANCHORS = [[255, 158, 56], [255, 69, 115], [116, 102, 255], [41, 204, 189]];
export const INK = "#f3ecdf", DIM = "#b3abb9", FAINT = "rgba(200,190,215,.24)", GROUND = "#0a0911";
export function phaseRGB(h) {
  h = (((h % 1) + 1) % 1) * 4; const i = Math.floor(h), a = ANCHORS[i % 4], b = ANCHORS[(i + 1) % 4]; let f = h - i; f = f * f * (3 - 2 * f);
  return a.map((x, k) => Math.round(x + (b[k] - x) * f));
}
export const phase = (h, alpha = 1) => { const [r, g, b] = phaseRGB(h); return `rgba(${r},${g},${b},${alpha})`; };
