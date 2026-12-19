// The field behind the page: one function phi(x, y; s, t), drawn as
// contour lines on the GPU. s is the reading parameter (engine.js), so the
// page never cuts between pictures: between section i and i + 1 the field
// is the convex blend (1 - u) f_i + u f_{i+1}, a homotopy you scroll along.
//
// Each f_k is a real physical picture, chosen to sit behind the section
// it belongs to (PHASES in continuum.js says which and why). The bright
// line is the nodal set phi = 0. The pointer is a probe: near it the net
// of contour levels gets finer, and the nodal set does not move, because
// it does not depend on how many levels you choose to draw.
//
// Without WebGL2 the page simply has no field; nothing else depends on it.

const VERT = `#version 300 es
in vec2 a;
void main() { gl_Position = vec4(a, 0.0, 1.0); }`;

const FRAG = `#version 300 es
precision highp float;
uniform vec2 uRes;
uniform float uTime;
uniform int uI;
uniform int uJ;
uniform float uU;
uniform vec3 uProbe;   // x, y in device pixels from top left; strength
uniform float uDrift;  // slow scroll parallax
uniform vec3 uCrest;
uniform vec3 uTrough;
uniform vec3 uSand;
uniform float uLight;
out vec4 o;

const float PI = 3.14159265359;

float chladni(vec2 p, float t) {
  // Two square-plate modes, cos(n pi x) cos(m pi y) - cos(m pi x) cos(n pi y),
  // swapping slowly; sand would gather on the bright nodal lines.
  vec2 q = p * 0.42;
  float f1 = cos(3.0 * PI * q.x) * cos(5.0 * PI * q.y) - cos(5.0 * PI * q.x) * cos(3.0 * PI * q.y);
  float f2 = cos(2.0 * PI * q.x) * cos(7.0 * PI * q.y) - cos(7.0 * PI * q.x) * cos(2.0 * PI * q.y);
  return 0.5 * mix(f1, f2, 0.5 + 0.5 * sin(t * 0.045));
}

vec2 probeMap(vec2 p, float t) {
  // A projective change of coordinates, (A p + b) / (c . p + 1), wandering.
  vec2 c = vec2(0.16 * sin(t * 0.06), 0.11 * cos(t * 0.043));
  mat2 A = mat2(1.0 + 0.18 * sin(t * 0.05), 0.22 * sin(t * 0.031), -0.18 * cos(t * 0.037), 1.0 - 0.12 * cos(t * 0.041));
  return (A * p + vec2(0.3 * sin(t * 0.02), 0.2 * cos(t * 0.027))) / (dot(c, p) + 1.0);
}

float sources(vec2 p, float t) {
  // Three coherent point sources: fringes where their phases cancel.
  vec2 s0 = vec2(-1.9, -1.15), s1 = vec2(0.2, -1.35), s2 = vec2(2.1, -0.95);
  float k = 15.0, w = 1.4;
  float r0 = length(p - s0), r1 = length(p - s1), r2 = length(p - s2);
  return (cos(k * r0 - w * t) + cos(k * r1 - w * t) + cos(k * r2 - w * t + 1.3)) / 2.2;
}

float blockMean(vec2 c, float b, float t) {
  float acc = 0.0;
  for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) acc += sources(c + (vec2(float(i), float(j)) - 0.5) * b * 0.5, t);
  return acc / 4.0;
}

float coarse(vec2 p, float t) {
  // The same fringes, block-averaged at a size that breathes, then read
  // back bilinearly between block centres: every wave shorter than a
  // block is gone, and the contours turn at the block seams.
  float b = 0.07 + 0.16 * (0.5 + 0.5 * sin(t * 0.11));
  vec2 g = p / b - 0.5;
  vec2 i0 = floor(g), f = g - i0;
  vec2 c = (i0 + 0.5) * b;
  float v00 = blockMean(c, b, t), v10 = blockMean(c + vec2(b, 0.0), b, t);
  float v01 = blockMean(c + vec2(0.0, b), b, t), v11 = blockMean(c + vec2(b), b, t);
  return mix(mix(v00, v10, f.x), mix(v01, v11, f.x), f.y);
}

float quasi(vec2 p, float t) {
  // Five plane waves 72 degrees apart: a quasicrystal.
  float acc = 0.0;
  for (int j = 0; j < 5; j++) {
    float a = float(j) * PI / 5.0;
    acc += cos(14.0 * dot(p, vec2(cos(a), sin(a))) + t * 0.16 * (j % 2 == 0 ? 1.0 : -1.0) + float(j));
  }
  return acc / 2.6;
}

float vortices(vec2 p, float t) {
  // A grating whose phase carries point defects of charge +1 and -1: each
  // fork is a vortex no smooth deformation can remove.
  vec2 v0 = vec2(-1.4 + 0.25 * sin(t * 0.07), 0.3 * cos(t * 0.05));
  vec2 v1 = vec2(-0.2, 0.55 + 0.2 * sin(t * 0.06));
  vec2 v2 = vec2(1.3 + 0.2 * cos(t * 0.05), -0.35);
  vec2 v3 = vec2(2.3, 0.7 * sin(t * 0.04));
  float ph = atan(p.y - v0.y, p.x - v0.x) - atan(p.y - v1.y, p.x - v1.x) + atan(p.y - v2.y, p.x - v2.x) - atan(p.y - v3.y, p.x - v3.x);
  return cos(7.0 * dot(p, vec2(0.92, 0.39)) + ph - t * 0.25);
}

float spiral(vec2 p, float t) {
  // A kinematic spiral wave, the shape a Belousov-Zhabotinsky dish draws.
  vec2 c0 = vec2(1.1, 0.1), c1 = vec2(-1.6, -0.5);
  vec2 d0 = p - c0, d1 = p - c1;
  float a = cos(6.0 * length(d0) + atan(d0.y, d0.x) - t * 0.7);
  float b = cos(6.0 * length(d1) - atan(d1.y, d1.x) - t * 0.7);
  float m = smoothstep(-0.6, 0.6, length(d1) - length(d0));
  return mix(b, a, m);
}

float phase(int k, vec2 p, float t) {
  if (k == 0) return chladni(p, t);
  if (k == 1) return chladni(probeMap(p, t), t);
  if (k == 2) return sources(p, t);
  if (k == 3) return coarse(p, t);
  if (k == 4) return quasi(p, t);
  if (k == 5) return vortices(p, t);
  return spiral(p, t);
}

void main() {
  vec2 frag = vec2(gl_FragCoord.x, uRes.y - gl_FragCoord.y);
  vec2 p = (frag - 0.5 * uRes) / uRes.y * 2.6 + vec2(0.0, uDrift);
  float t = uTime;
  float a = phase(uI, p, t);
  float phi = uU > 0.0 ? mix(a, phase(uJ, p, t), uU) : a;

  // The probe refines the net locally; it never moves phi = 0.
  float near = uProbe.z * exp(-dot(frag - uProbe.xy, frag - uProbe.xy) / (190.0 * 190.0 * uRes.y / 900.0 * uRes.y / 900.0));
  float levels = 3.0 * (1.0 + 2.5 * near);
  float v = phi * levels;
  float fw = max(fwidth(v), 1e-4);
  float d = abs(fract(v + 0.5) - 0.5) / fw;
  float line = 1.0 - clamp(d - 0.25, 0.0, 1.0);
  float fz = max(fwidth(phi), 1e-4);
  float zero = 1.0 - clamp(abs(phi) / fz - 0.35, 0.0, 1.0);

  vec3 hue = phi >= 0.0 ? uCrest : uTrough;
  float tint = smoothstep(0.0, 1.2, abs(phi)) * (uLight > 0.5 ? 0.03 : 0.035);
  float la = line * (uLight > 0.5 ? 0.22 : 0.17) * (1.0 + 0.8 * near);
  float za = zero * (uLight > 0.5 ? 0.42 : 0.4);
  vec3 col = hue * (tint + la) + uSand * za;
  float alpha = clamp(tint + la + za, 0.0, 1.0);
  o = vec4(col, alpha);
}`;

export function initField(canvas, { getPlace, palette, reduced, onFrame, onPalette, kick }) {
  const gl = canvas.getContext("webgl2", { premultipliedAlpha: true, antialias: false, alpha: true });
  if (!gl) { canvas.remove(); return null; }
  const compile = (type, src) => {
    const sh = gl.createShader(type);
    gl.shaderSource(sh, src);
    gl.compileShader(sh);
    if (!gl.getShaderParameter(sh, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(sh));
    return sh;
  };
  let prog;
  try {
    prog = gl.createProgram();
    gl.attachShader(prog, compile(gl.VERTEX_SHADER, VERT));
    gl.attachShader(prog, compile(gl.FRAGMENT_SHADER, FRAG));
    gl.linkProgram(prog);
    if (!gl.getProgramParameter(prog, gl.LINK_STATUS)) throw new Error(gl.getProgramInfoLog(prog));
  } catch (e) { console.warn("field disabled:", e.message); canvas.remove(); return null; }
  gl.useProgram(prog);
  const buf = gl.createBuffer();
  gl.bindBuffer(gl.ARRAY_BUFFER, buf);
  gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 3, -1, -1, 3]), gl.STATIC_DRAW);
  const loc = gl.getAttribLocation(prog, "a");
  gl.enableVertexAttribArray(loc);
  gl.vertexAttribPointer(loc, 2, gl.FLOAT, false, 0, 0);
  const U = Object.fromEntries(["uRes", "uTime", "uI", "uJ", "uU", "uProbe", "uDrift", "uCrest", "uTrough", "uSand", "uLight"].map((n) => [n, gl.getUniformLocation(prog, n)]));
  gl.enable(gl.BLEND);
  gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);

  const state = { t: 0, probe: { x: -1e4, y: -1e4, k: 0, target: 0, lastMove: 0 }, dirty: true, scale: 1 };
  const setColours = (p) => {
    const f = (k) => p.rgb[k].map((v) => v / 255);
    gl.uniform3fv(U.uCrest, f("crest"));
    gl.uniform3fv(U.uTrough, f("trough"));
    gl.uniform3fv(U.uSand, f("sand"));
    gl.uniform1f(U.uLight, p.light ? 1 : 0);
    state.dirty = true;
  };
  setColours(palette());
  onPalette(setColours);

  const resize = () => {
    // The field is soft by nature: render below device resolution.
    state.scale = Math.min(1.5, window.devicePixelRatio || 1);
    canvas.width = Math.round(innerWidth * state.scale);
    canvas.height = Math.round(innerHeight * state.scale);
    gl.viewport(0, 0, canvas.width, canvas.height);
    state.dirty = true;
  };
  resize();
  addEventListener("resize", () => { resize(); kick(); });
  addEventListener("scroll", () => { state.dirty = true; kick(); }, { passive: true });
  addEventListener("pointermove", (e) => {
    if (e.pointerType === "touch") return;
    state.probe.x = e.clientX; state.probe.y = e.clientY;
    state.probe.target = 1; state.probe.lastMove = performance.now();
    state.dirty = true;
    kick();
  }, { passive: true });
  document.addEventListener("pointerleave", () => { state.probe.target = 0; state.dirty = true; kick(); });

  let lastDraw = 0;
  onFrame((now, dt) => {
    const still = reduced();
    const pr = state.probe;
    if (!still && now - pr.lastMove > 2600) pr.target = 0;
    const before = pr.k;
    pr.k += (pr.target - pr.k) * Math.min(1, dt * (still ? 60 : 3));
    if (Math.abs(pr.k - before) > 1e-3) state.dirty = true;
    if (!still) state.t += dt;
    // About 30 frames a second is plenty for a field this slow.
    if (still && !state.dirty) return;
    if (!still && now - lastDraw < 32 && !state.dirty) return;
    lastDraw = now;
    state.dirty = false;
    const pl = getPlace();
    gl.uniform2f(U.uRes, canvas.width, canvas.height);
    gl.uniform1f(U.uTime, still ? 40 : 40 + state.t);
    gl.uniform1i(U.uI, pl.i);
    gl.uniform1i(U.uJ, pl.j);
    gl.uniform1f(U.uU, pl.u);
    gl.uniform3f(U.uProbe, pr.x * state.scale, pr.y * state.scale, pr.k);
    gl.uniform1f(U.uDrift, (scrollY * 0.00025) % 40);
    gl.clearColor(0, 0, 0, 0);
    gl.clear(gl.COLOR_BUFFER_BIT);
    gl.drawArrays(gl.TRIANGLES, 0, 3);
  });
  return { state, probeStrength: () => state.probe.k };
}
