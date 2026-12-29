// The stage: one WebGL2 canvas behind the page and one set of points on it.
//
// Every chapter hands the stage a target for each point (or a law of motion),
// and the points travel there. No point is ever created or destroyed between
// chapters: the picture is always a transformation of the picture before it.
//
// State lives in two float textures (position in R^4, appearance). A step
// shader moves it; a vertex shader rotates it in R^4 and projects it. An
// optional backdrop shader draws a continuous field behind the points.
import { SIM_WORLDS, BACKDROPS } from "./shaders.js";

const VERT_QUAD = `#version 300 es
out vec2 uv; void main(){ vec2 p = vec2((gl_VertexID<<1)&2, gl_VertexID&2); uv = p; gl_Position = vec4(p*2.-1., 0., 1.); }`;

const SIM = `#version 300 es
precision highp float; precision highp int; precision highp sampler2D;
uniform sampler2D uPos, uAtt, uA, uB, uC, uH;
uniform float uT, uDt, uRate, uJump; uniform int uMode, uFrame; uniform vec4 uP, uQ; uniform vec4 uW[6];
layout(location=0) out vec4 oPos; layout(location=1) out vec4 oAtt;
const float TAU = 6.283185307179586;
uvec3 pcg(uvec3 v){ v = v*1664525u+1013904223u; v.x+=v.y*v.z; v.y+=v.z*v.x; v.z+=v.x*v.y; v^=v>>16u; v.x+=v.y*v.z; v.y+=v.z*v.x; v.z+=v.x*v.y; return v; }
vec3 rnd(ivec2 p, int k){ return vec3(pcg(uvec3(p, k)))/4294967295.; }
${SIM_WORLDS}
void main(){
  ivec2 ij = ivec2(gl_FragCoord.xy);
  vec4 p = texelFetch(uPos, ij, 0), at = texelFetch(uAtt, ij, 0);
  vec4 a = texelFetch(uA, ij, 0), b = texelFetch(uB, ij, 0), c = texelFetch(uC, ij, 0);
  vec3 r0 = rnd(ij, 7), rf = rnd(ij, uFrame + 11);
  float s = c.y == 0. ? c.x : fract(c.x + c.y*uT);
  vec4 T = mix(a, b, s); float hue = c.z, size = c.w; bool free = false;
  world(p, at, T, hue, size, free, r0, rf, c);
  float k = 1. - exp(-uDt*uRate*(.45 + 1.7*r0.x));
  // A point on a flowing segment must not be dragged back across the figure when it wraps.
  if (c.y != 0. && distance(p, T) < .35*distance(a, b) + .06) k = max(k, 1. - exp(-uDt*14.));
  if (uJump > .5) k = 1.;
  if (!free) {
    vec4 d = T - p;
    float far = smoothstep(.02, .8, length(d));
    vec3 swirl = cross(d.xyz, vec3(.35, .9, .25))*.55*far*(1.-uJump);
    p += d*k + vec4(swirl*k, 0.);
  }
  float ka = uJump > .5 ? 1. : 1. - exp(-uDt*3.);
  if (uMode != 5) { float dh = fract(hue - at.x + .5) - .5; at.x = fract(at.x + dh*ka); }
  at.y += (size - at.y)*ka;
  if (any(isnan(p)) || any(isinf(p))) p = any(isnan(a)) ? vec4(0.) : a;
  if (any(isnan(at))) at = vec4(.5, 1., 0., 0.);
  oPos = p; oAtt = at;
}`;

const DRAW_V = `#version 300 es
precision highp float; precision highp sampler2D;
uniform sampler2D uPos, uAtt; uniform mat4 uR; uniform vec4 uCam; uniform vec2 uShift, uScale; uniform vec3 uPtr; uniform float uD4, uPx, uGain, uHue, uWhite;
out vec3 vCol; out float vA;
vec3 phase(float h){
  h = fract(h)*4.; vec3 c0=vec3(1.,.62,.22), c1=vec3(1.,.27,.45), c2=vec3(.40,.34,1.), c3=vec3(.16,.80,.74);
  float f = fract(h); f = f*f*(3.-2.*f); int i = int(h);
  return i==0?mix(c0,c1,f): i==1?mix(c1,c2,f): i==2?mix(c2,c3,f): mix(c3,c0,f); }
void main(){
  int w = textureSize(uPos,0).x; ivec2 ij = ivec2(gl_VertexID % w, gl_VertexID / w);
  vec4 q = uR*texelFetch(uPos, ij, 0); vec4 at = texelFetch(uAtt, ij, 0);
  float s4 = uD4 > 0. ? uD4/max(uD4 - q.w, .2) : 1.; vec3 p = q.xyz*s4;
  float z = uCam.x - p.z; vec2 ndc = p.xy*uCam.y/max(z, .05)*uScale + uShift;
  vec2 d = (ndc - uPtr.xy)/uScale; float m = length(d);
  ndc += (d/max(m,1e-4))*uScale*uPtr.z*.16*exp(-m*m*30.);
  gl_Position = z < .06 ? vec4(2.,2.,2.,1.) : vec4(ndc, 0., 1.);
  float px = uPx*at.y*uCam.x/max(z,.2)*mix(1., s4, .6);
  gl_PointSize = clamp(px, 1., 40.);
  vA = uGain*min(1., px*px)*clamp(1.6 - .5*z/uCam.x, .25, 1.5)/(1. + max(px-3., 0.)*.12);
  vec3 c = phase(at.x + uHue); vCol = mix(c, vec3(1.,.93,.84), clamp(at.y - 1.5, 0., 1.)*uWhite);
}`;
const DRAW_F = `#version 300 es
precision mediump float; in vec3 vCol; in float vA; out vec4 o;
void main(){ vec2 d = gl_PointCoord*2.-1.; float r = dot(d,d); if (r > 1.) discard; o = vec4(vCol*vA*exp(-r*2.6), 1.); }`;

const BLUR = `#version 300 es
precision mediump float; uniform sampler2D uS; uniform vec2 uD; in vec2 uv; out vec4 o;
void main(){ vec3 c = texture(uS,uv).rgb*.227; c += (texture(uS,uv+uD*1.385).rgb+texture(uS,uv-uD*1.385).rgb)*.316; c += (texture(uS,uv+uD*3.23).rgb+texture(uS,uv-uD*3.23).rgb)*.0702; o = vec4(c,1.); }`;
const FINAL = `#version 300 es
precision highp float; uniform sampler2D uS, uB; uniform vec3 uGround; uniform float uDim, uSeed; in vec2 uv; out vec4 o;
void main(){
  vec3 c = texture(uS,uv).rgb + texture(uB,uv).rgb*.85; c *= uDim;
  vec2 q = uv-.5; c *= 1. - dot(q,q)*.55;
  c = 1. - exp(-c*1.25);
  float n = fract(sin(dot(gl_FragCoord.xy + uSeed, vec2(12.9898,78.233)))*43758.5453);
  o = vec4(uGround*(1.-dot(q,q)*.7) + c*(1.-uGround) + (n-.5)/200., 1.);
}`;

export function createStage(canvas, { count, maxDpr = 1.5, reduced = false, hold = false } = {}) {
  const gl = canvas.getContext("webgl2", { antialias: false, alpha: false, powerPreference: "high-performance" });
  if (!gl) return null;
  const f32 = gl.getExtension("EXT_color_buffer_float");
  if (!f32) return null;
  gl.getExtension("OES_texture_float_linear");

  const compile = (vs, fs) => {
    const p = gl.createProgram();
    for (const [type, src] of [[gl.VERTEX_SHADER, vs], [gl.FRAGMENT_SHADER, fs]]) {
      const s = gl.createShader(type); gl.shaderSource(s, src); gl.compileShader(s);
      if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(s));
      gl.attachShader(p, s);
    }
    gl.linkProgram(p);
    if (!gl.getProgramParameter(p, gl.LINK_STATUS)) throw new Error(gl.getProgramInfoLog(p));
    const u = {};
    for (let i = 0; i < gl.getProgramParameter(p, gl.ACTIVE_UNIFORMS); i++) {
      const { name } = gl.getActiveUniform(p, i); u[name.replace("[0]", "")] = gl.getUniformLocation(p, name);
    }
    return { p, u };
  };
  const vao = gl.createVertexArray(); gl.bindVertexArray(vao);

  const tex = (w, h, internal, format, type, filter = gl.NEAREST, data = null, wrap = gl.CLAMP_TO_EDGE) => {
    const t = gl.createTexture(); gl.bindTexture(gl.TEXTURE_2D, t);
    gl.texImage2D(gl.TEXTURE_2D, 0, internal, w, h, 0, format, type, data);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, filter); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, filter);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, wrap); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, wrap);
    return t;
  };
  const fbo = (...ts) => {
    const f = gl.createFramebuffer(); gl.bindFramebuffer(gl.FRAMEBUFFER, f);
    ts.forEach((t, i) => gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0 + i, gl.TEXTURE_2D, t, 0));
    gl.drawBuffers(ts.map((_, i) => gl.COLOR_ATTACHMENT0 + i));
    return f;
  };

  // Points
  const side = Math.floor(Math.sqrt(count)), N = side * side;
  const F = (data) => tex(side, side, gl.RGBA32F, gl.RGBA, gl.FLOAT, gl.NEAREST, data);
  const seed = new Float32Array(4 * N), look = new Float32Array(4 * N);
  for (let i = 0; i < N; i++) {
    seed[4 * i] = (Math.random() - 0.5) * 5; seed[4 * i + 1] = (Math.random() - 0.5) * 3.4;
    look[4 * i] = Math.random(); look[4 * i + 1] = 0.6;
  }
  const state = [0, 1].map(() => { const pos = F(seed), att = F(look); return { pos, att, f: fbo(pos, att) }; });
  let cur = 0;
  const tA = F(seed), tB = F(seed), tC = F(look);
  const upload = (t, data) => { gl.bindTexture(gl.TEXTURE_2D, t); gl.texSubImage2D(gl.TEXTURE_2D, 0, 0, 0, side, side, gl.RGBA, gl.FLOAT, data); };

  // A reaction–diffusion field the points can ride on.
  const RD = 256;
  const rdT = [0, 1].map(() => { const t = tex(RD, RD, gl.RGBA16F, gl.RGBA, gl.HALF_FLOAT, gl.LINEAR, null, gl.REPEAT); return { t, f: fbo(t) }; });
  let rdCur = 0, rdSeeded = false;

  const sim = compile(VERT_QUAD, SIM), draw = compile(DRAW_V, DRAW_F), blur = compile(VERT_QUAD, BLUR), fin = compile(VERT_QUAD, FINAL);
  const backs = {};
  const back = (name) => (backs[name] ??= compile(VERT_QUAD, BACKDROPS[name]));

  let W = 0, H = 0, dpr = 1, scene = null, bl = [], quality = 1;
  function resize() {
    dpr = Math.min(devicePixelRatio || 1, maxDpr) * quality;
    const w = Math.max(2, Math.round(canvas.clientWidth * dpr)), h = Math.max(2, Math.round(canvas.clientHeight * dpr));
    if (w === W && h === H) return;
    W = canvas.width = w; H = canvas.height = h;
    for (const x of [scene, ...bl]) if (x) { gl.deleteTexture(x.t); gl.deleteFramebuffer(x.f); }
    const mk = (w, h) => { const t = tex(w, h, gl.RGBA16F, gl.RGBA, gl.HALF_FLOAT, gl.LINEAR); return { t, f: fbo(t), w, h }; };
    scene = mk(W, H); const bw = Math.max(2, W >> 2), bh = Math.max(2, H >> 2); bl = [mk(bw, bh), mk(bw, bh)];
  }

  const bind = (unit, t, loc) => { gl.activeTexture(gl.TEXTURE0 + unit); gl.bindTexture(gl.TEXTURE_2D, t); gl.uniform1i(loc, unit); };
  const quad = () => gl.drawArrays(gl.TRIANGLES, 0, 3);

  // View: yaw and pitch, three rotations into the fourth axis, and a camera.
  const view = { yaw: 0, pitch: 0, xw: 0, yw: 0, zw: 0, cam: 3.2, zoom: 1, d4: 0 };
  const goal = { ...view };
  const R = new Float32Array(16);
  function rotation() {
    const m = [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1];
    const rot = (a, b, th) => { // left-multiply by a rotation in the (a, b) plane
      const c = Math.cos(th), s = Math.sin(th);
      for (let k = 0; k < 4; k++) { const x = m[4 * a + k], y = m[4 * b + k]; m[4 * a + k] = c * x - s * y; m[4 * b + k] = s * x + c * y; }
    };
    rot(0, 3, view.xw); rot(1, 3, view.yw); rot(2, 3, view.zw); rot(0, 2, view.yaw); rot(1, 2, view.pitch);
    for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) R[4 * j + i] = m[4 * i + j];
  }
  const shift = [0, 0], shiftGoal = [0, 0];
  const scale = () => { const a = W / H, s = Math.min(1, a * 1.15); return [s / a, s]; };

  const S = {
    gl, N, side, view, goal, pointer: { x: 0, y: 0, on: 0, down: false }, ground: [0.02, 0.02, 0.035], groundGoal: [0.02, 0.02, 0.035],
    world: { mode: 0, rate: 2, gain: 1, px: 1.5 }, P: [0, 0, 0, 0], Q: [0, 0, 0, 0], waves: new Float32Array(24), time: 0, dim: 1, dimGoal: 1, hue: 0, share: 1,
    setTargets({ A, B, C }) { if (A) { upload(tA, A); upload(tB, B || A); } if (C) upload(tC, C); },
    setShift(x, y) { shiftGoal[0] = x; shiftGoal[1] = y; },
    seedPattern() { rdSeeded = false; },
    // Where a point of R^4 lands on the page, in CSS pixels.
    project(p) {
      const q = [0, 1, 2, 3].map((i) => [0, 1, 2, 3].reduce((s, j) => s + R[4 * j + i] * (p[j] || 0), 0));
      const s4 = view.d4 > 0 ? view.d4 / Math.max(view.d4 - q[3], 0.2) : 1, z = view.cam - q[2] * s4, [sx, sy] = scale();
      const f = view.cam * view.zoom * 0.62;
      const x = (q[0] * s4 * f) / z * sx + shift[0], y = (q[1] * s4 * f) / z * sy + shift[1];
      return { x: (x * 0.5 + 0.5) * canvas.clientWidth, y: (0.5 - y * 0.5) * canvas.clientHeight, z };
    },
    // Page position to the z = 0 plane of an unrotated world.
    unproject(px, py) {
      const [sx, sy] = scale(), f = view.zoom * 0.62;
      return [((px / canvas.clientWidth) * 2 - 1 - shift[0]) / sx / f, (1 - (py / canvas.clientHeight) * 2 - shift[1]) / sy / f];
    },
    frame, resize, settle, lost: false,
  };

  function step(dt, jump) {
    const w = S.world, next = 1 - cur;
    gl.bindFramebuffer(gl.FRAMEBUFFER, state[next].f); gl.viewport(0, 0, side, side); gl.disable(gl.BLEND);
    gl.useProgram(sim.p); const u = sim.u;
    bind(0, state[cur].pos, u.uPos); bind(1, state[cur].att, u.uAtt); bind(2, tA, u.uA); bind(3, tB, u.uB); bind(4, tC, u.uC); bind(5, rdT[rdCur].t, u.uH);
    gl.uniform1f(u.uT, S.time); gl.uniform1f(u.uDt, dt); gl.uniform1f(u.uRate, w.rate ?? 2); gl.uniform1f(u.uJump, jump ? 1 : 0);
    gl.uniform1i(u.uMode, w.mode | 0); gl.uniform1i(u.uFrame, frameNo & 0xffff); gl.uniform4fv(u.uP, S.P); gl.uniform4fv(u.uQ, S.Q); gl.uniform4fv(u.uW, S.waves);
    quad(); cur = next;
  }

  function pattern(steps) {
    const { p, u } = back("pattern");
    gl.useProgram(p); gl.viewport(0, 0, RD, RD); gl.disable(gl.BLEND);
    for (let i = 0; i < steps; i++) {
      gl.bindFramebuffer(gl.FRAMEBUFFER, rdT[1 - rdCur].f); bind(0, rdT[rdCur].t, u.uS);
      gl.uniform1i(u.uInit, rdSeeded ? 0 : 1); gl.uniform4fv(u.uP, S.P); gl.uniform4fv(u.uQ, S.Q); quad(); rdSeeded = true; rdCur = 1 - rdCur;
    }
  }

  let frameNo = 0, slow = 0, lastBack = null, backFade = 0;
  function frame(dt) {
    if (S.lost) return;
    resize(); frameNo++;
    const e = reduced ? 1 : 1 - Math.exp(-dt * 2.6), eq = reduced ? 1 : 1 - Math.exp(-dt * 6);
    for (const k of ["yaw", "pitch", "xw", "yw", "zw"]) view[k] += (goal[k] - view[k]) * eq;
    for (const k of ["cam", "zoom", "d4"]) view[k] += (goal[k] - view[k]) * e;
    for (let i = 0; i < 2; i++) shift[i] += (shiftGoal[i] - shift[i]) * e;
    for (let i = 0; i < 3; i++) S.ground[i] += (S.groundGoal[i] - S.ground[i]) * e;
    S.dim += (S.dimGoal - S.dim) * eq;
    rotation();
    if (S.world.pattern) pattern(reduced ? 0 : S.world.pattern);
    if (!reduced) step(dt, false); else step(1 / 60, S.world.mode !== 1);

    gl.bindFramebuffer(gl.FRAMEBUFFER, scene.f); gl.viewport(0, 0, W, H); gl.clearColor(0, 0, 0, 1); gl.clear(gl.COLOR_BUFFER_BIT);
    const want = S.world.backdrop || null;
    if (want && want !== lastBack && backFade < 0.02) lastBack = want;
    const up = want && want === lastBack;
    backFade += ((up ? 1 : 0) - backFade) * (reduced ? 1 : 1 - Math.exp(-dt * (up ? 1.6 : 5)));
    if (lastBack && backFade > 0.01) {
      const { p, u } = back(lastBack), [sx, sy] = scale(); gl.useProgram(p);
      gl.uniform2f(u.uRes, W, H); gl.uniform1f(u.uT, S.time); gl.uniform1f(u.uFade, backFade); gl.uniform4fv(u.uP, S.P); gl.uniform4fv(u.uQ, S.Q);
      gl.uniform2fv(u.uShift, shift); gl.uniform2f(u.uScale, sx, sy); gl.uniform3f(u.uView, view.yaw, view.pitch, view.zoom); quad();
    }
    gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE); gl.useProgram(draw.p);
    const u = draw.u, w = S.world, [sx, sy] = scale(), n = Math.floor(N * S.share);
    bind(0, state[cur].pos, u.uPos); bind(1, state[cur].att, u.uAtt); gl.uniformMatrix4fv(u.uR, false, R);
    gl.uniform4f(u.uCam, view.cam, view.cam * view.zoom * 0.62, 0, 0); gl.uniform2fv(u.uShift, shift); gl.uniform2f(u.uScale, sx, sy);
    const ptr = S.pointer; gl.uniform3f(u.uPtr, ptr.x, ptr.y, w.calm ? 0 : ptr.on);
    gl.uniform1f(u.uD4, view.d4 > 0.5 ? view.d4 : 0); gl.uniform1f(u.uPx, (w.px ?? 1.5) * dpr * Math.min(1.2, Math.max(0.75, canvas.clientHeight / 900)));
    gl.uniform1f(u.uGain, (w.gain ?? 1) * 0.42 * Math.pow(200000 / n, 0.55)); gl.uniform1f(u.uHue, S.hue); gl.uniform1f(u.uWhite, w.white ?? 0.42);
    gl.drawArrays(gl.POINTS, 0, n); gl.disable(gl.BLEND);

    gl.useProgram(blur.p); gl.viewport(0, 0, bl[0].w, bl[0].h);
    let src = scene.t;
    for (let i = 0; i < 4; i++) {
      const r = i < 2 ? 1 : 2.6; gl.bindFramebuffer(gl.FRAMEBUFFER, bl[i & 1].f); bind(0, src, blur.u.uS);
      gl.uniform2f(blur.u.uD, i & 1 ? 0 : r / bl[0].w, i & 1 ? r / bl[0].h : 0); quad(); src = bl[i & 1].t;
    }
    gl.bindFramebuffer(gl.FRAMEBUFFER, null); gl.viewport(0, 0, W, H); gl.useProgram(fin.p);
    bind(0, scene.t, fin.u.uS); bind(1, bl[1].t, fin.u.uB); gl.uniform3fv(fin.u.uGround, S.ground); gl.uniform1f(fin.u.uDim, S.dim); gl.uniform1f(fin.u.uSeed, frameNo % 61); quad();

    // Fit the picture to the machine: resolution first, then the number of points drawn.
    if (!reduced && !hold) {
      slow = slow * 0.96 + (dt > 0.03 ? 1 : 0) * 0.04;
      if (slow > 0.7) { slow = 0; if (quality > 0.55) quality -= 0.2; else if (S.share > 0.3) S.share *= 0.7; }
    }
  }
  // For visitors who asked for less motion: run the law of motion out of sight and show where it ends.
  function settle(n = 2, { fresh = false, grow = 0 } = {}) {
    if (fresh) upload(state[cur].pos, seed);
    if (grow) pattern(grow);
    for (let i = 0; i < n; i++) { frameNo++; step(1 / 30, S.world.mode !== 1); }
  }

  resize();
  canvas.addEventListener("webglcontextlost", (e) => { e.preventDefault(); S.lost = true; canvas.dispatchEvent(new CustomEvent("stagelost")); });
  return S;
}
