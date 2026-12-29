// Laws of motion for the points, and the continuous fields behind them.
// GLSL only; the numbers fed in come from math.js, where they are tested.

// world() may change a point's target T, its hue and size, or move it freely.
export const SIM_WORLDS = `
float plate(vec2 q){ q *= 3.141592653589793; return cos(uP.x*q.x)*cos(uP.y*q.y) - cos(uP.y*q.x)*cos(uP.x*q.y); }
void world(inout vec4 p, inout vec4 at, inout vec4 T, inout float hue, inout float size, inout bool free, vec3 r0, vec3 rf, vec4 c){
  if (uMode == 1) {            // sand on a vibrating plate: kicked wherever the plate moves
    free = true; float f = plate(p.xy), rad = sqrt(-2.*log(max(rf.x, 1e-6)));
    vec2 e = vec2(.004, 0.); vec2 gr = vec2(plate(p.xy+e)-plate(p.xy-e), plate(p.xy+e.yx)-plate(p.xy-e.yx))/.008;
    float reach = abs(f)/sqrt(dot(gr,gr) + 9.*f*f + .4), g = min(reach*3., 1.);   // about the distance to the nearest still line
    p.xy += sqrt(uDt)*(.012 + .8*reach*uP.w)*rad*vec2(cos(TAU*rf.y), sin(TAU*rf.y));
    p.xy -= gr*f/(6.+dot(gr,gr))*min(1., uDt*2.2);
    p.zw += (vec2((r0.z-.5)*.02 + g*.05*(rf.z-.5), 0.) - p.zw)*min(1., uDt*4.);
    vec2 L = uQ.xy; p.xy = mod(p.xy + L, 2.*L) - L;
    hue = uP.z + .13*f + .05*r0.y; size = mix(1.35, .55, smoothstep(0., .4, g));
  } else if (uMode == 2) {     // a sheet lifted by the living pattern
    float v = clamp(texture(uH, T.xy*uQ.y + .5).r*1.6, -1., 1.); T.z = v*uQ.x; hue = .56 - .27*v; size *= .75 + .65*max(v, 0.);
  } else if (uMode == 3) {     // a sheet of superposed plane waves
    float z = 0.; for (int i = 0; i < 6; i++) z += uW[i].z*cos(TAU*(uW[i].x*T.x + uW[i].y*T.y) + uW[i].w);
    T.z = z*c.y*uQ.x + T.z*(1.-uQ.y); hue += z*uQ.z*.5;
  } else if (uMode == 4) {     // a boost: x is space, y is time
    float ch = cosh(uP.x), sh = sinh(uP.x); T.xy = vec2(ch*T.x - sh*T.y, ch*T.y - sh*T.x);
    size *= smoothstep(uP.y, uP.y*.85, abs(T.y))*smoothstep(uP.y*1.45, uP.y*1.2, abs(T.x));
  } else if (uMode == 5) {     // coupled clocks: hue is the phase itself
    float th = (uQ.z > .5 ? rf.x : at.x)*TAU; th += uDt*(uP.y + uP.z*c.z + uP.x*uQ.x*sin(uQ.y - th)); at.x = fract(th/TAU);
    float beat = pow(.5 + .5*cos(th), 6.); size = c.w*(.72 + .75*beat); T.xyz *= 1. + .05*beat;
  } else if (uMode == 6) {     // circular motion, each ring at its own rate
    float q = c.y*uT, cs = cos(q), sn = sin(q); T.xy = mat2(cs, sn, -sn, cs)*T.xy;
  } else if (uMode == 7) {     // shells inside a black hole; ripples grow where their squared speed is negative
    float r = length(T.xyz), bh = uP.y*2./(r*r*r), s7 = uQ.x > .5 ? bh : uP.x*bh/(1.+bh), c2 = 1. - 3.*s7; vec3 n = T.xyz/max(r,1e-4);
    float ph = atan(n.z, n.x), lob = sin(uP.z*acos(clamp(n.y,-1.,1.)))*cos(floor(uP.z*.5)*ph + r*2.);
    float amp = c2 > 0. ? .006*sin(uT*3.*sqrt(c2) + r*9.) : .01*exp(min(uP.w*sqrt(-c2)*(1.6 - r)*2.2, 3.4))*(.75 + .25*sin(uT*7. + r0.x*3.));
    T.xyz *= uQ.y*(1. + clamp(lob*amp, -.3, .42)); hue = c2 > 0. ? mix(.62, .52, clamp(c2,0.,1.)) : mix(.2, .04, clamp(-c2*.6,0.,1.)); size *= c2 > 0. ? .8 : 1.5;
    float core = uP.x > 1. || uQ.x > .5 ? 0. : smoothstep(.62, .3, r); size *= 1. + .5*core; hue += .03*core;
  }
}`;

const COMMON = `#version 300 es
precision highp float; precision highp int; in vec2 uv; out vec4 o;
uniform vec2 uRes, uShift, uScale; uniform float uT, uFade; uniform vec3 uView; uniform vec4 uP, uQ;
const float TAU = 6.283185307179586;
vec3 phase(float h){
  h = fract(h)*4.; vec3 c0=vec3(1.,.62,.22), c1=vec3(1.,.27,.45), c2=vec3(.40,.34,1.), c3=vec3(.16,.80,.74);
  float f = fract(h); f = f*f*(3.-2.*f); int i = int(h);
  return i==0?mix(c0,c1,f): i==1?mix(c1,c2,f): i==2?mix(c2,c3,f): mix(c3,c0,f); }
vec2 plane(){ return ((uv*2.-1.) - uShift)/uScale/(uView.z*.62); }
`;

export const BACKDROPS = {
  // Two slits. uP = (separation, wavenumber, visibility, slit x); uQ = (screen x, -, -, -).
  waves: `${COMMON}
void main(){
  vec2 p = plane(); float x = p.x - uP.w; vec3 c = vec3(0.);
  float r1 = length(vec2(x, p.y - uP.x*.5)), r2 = length(vec2(x, p.y + uP.x*.5)), k = uP.y, w = uT*5.;
  if (x > 0.) {
    float a1 = 1./sqrt(max(r1,.03)), a2 = 1./sqrt(max(r2,.03));
    vec2 s1 = a1*vec2(cos(k*r1), sin(k*r1)), s2 = a2*vec2(cos(k*r2), sin(k*r2)), s = s1 + s2;
    float I = a1*a1 + a2*a2 + 2.*uP.z*dot(s1, s2);
    float th = atan(s.y, s.x) - w, crest = .5 + .5*cos(th);
    float lone = .5 + .25*cos(k*r1-w) + .25*cos(k*r2-w);
    c = phase(th/TAU)*I*mix(lone*.6, crest*crest, uP.z)*.3;
    c *= smoothstep(uQ.x - uP.w + .02, uQ.x - uP.w - .02, x);
  } else {
    float th = k*x - w, crest = .5+.5*cos(th); c = phase(th/TAU)*crest*crest*.3*smoothstep(-1.5, -.1, x);
  }
  float wall = smoothstep(.012, .004, abs(x)); float gap = min(abs(p.y - uP.x*.5), abs(p.y + uP.x*.5));
  c = mix(c, vec3(.55,.5,.44)*smoothstep(1.35, .9, abs(p.y)), wall*smoothstep(.025, .035, gap));
  c *= smoothstep(1.5, .75, abs(p.y));
  o = vec4(c*uFade, 1.);
}`,
  // Light bent by a Schwarzschild black hole, one ray per pixel. Lengths in units of r_s.
  // uP = (disk inner edge, disk outer edge, brightness, spin of the pattern).
  hole: `${COMMON}
float h2(vec2 p){ return fract(sin(dot(p, vec2(127.1,311.7)))*43758.5453); }
float vn(vec2 p){ vec2 i=floor(p), f=fract(p); f=f*f*(3.-2.*f); return mix(mix(h2(i),h2(i+vec2(1,0)),f.x), mix(h2(i+vec2(0,1)),h2(i+vec2(1,1)),f.x), f.y); }
vec3 sky(vec3 d){ vec2 g = vec2(atan(d.z,d.x)*24., asin(clamp(d.y,-1.,1.))*30.); vec2 i=floor(g); float r=h2(i); vec2 q=fract(g)-.5-(vec2(h2(i+3.),h2(i+7.))-.5)*.7;
  float s = r > .86 ? exp(-dot(q,q)*260.)*(r-.82)*7. : 0.; float band = exp(-pow(d.y*2.3+.35*sin(atan(d.z,d.x)*2.),2.)*2.); return mix(vec3(1.),phase(h2(i+9.)),.5)*s + phase(.55+.2*d.x)*band*.035*(.4+vn(g*.35)); }
void main(){
  vec2 p = plane(); float cp=cos(uView.y), sp=sin(uView.y), cy=cos(uView.x), sy=sin(uView.x), D=17.;
  mat3 M = mat3(cy,0.,-sy, 0.,1.,0., sy,0.,cy)*mat3(1.,0.,0., 0.,cp,sp, 0.,-sp,cp);
  vec3 x = M*vec3(0.,0.,D), v = normalize(M*vec3(p*6.4, -D)); vec3 hv = cross(x,v); float h = dot(hv,hv); vec3 c = vec3(0.); float T = 1.; bool dead=false;
  for (int i=0;i<110;i++){
    float r = length(x); if (r<1.01){ dead=true; break; } if (r>24. && dot(x,v)>0.) break;
    float dt = clamp(r*.09, .035, 1.3); vec3 a = -1.5*h*x/pow(r,5.); vec3 y = x; v += a*dt*.5; x += v*dt; r = length(x); v += -1.5*h*x/pow(max(r,.9),5.)*dt*.5;
    if (y.y*x.y < 0.){ vec3 q = mix(y, x, y.y/(y.y-x.y)); float R = length(q.xz);
      if (R>uP.x && R<uP.y){ float om = sqrt(.5/(R*R*R)), an = atan(q.z,q.x) + om*uT*uP.w; 
        float n = vn(vec2(R*3.2, 0.)+3.*vec2(cos(an),sin(an))*2.)*.6+vn(vec2(R*9.,an*0.)+7.*vec2(cos(an),sin(an)))*.4;
        vec3 vd = normalize(vec3(q.z,0.,-q.x))*sqrt(.5/(R-1.)); float g = sqrt(max(1.-1.5/R,.02))/(1.+dot(vd,normalize(v)));
        float e = pow(uP.x/R,1.7)*smoothstep(uP.y,uP.y*.6,R)*smoothstep(uP.x,uP.x*1.08,R)*(.35+1.2*n)*pow(g,3.5);
        c += T*mix(phase(.02+.28*(R-uP.x)/(uP.y-uP.x)), vec3(1.,.95,.85), clamp(e*.35,0.,.6))*e*uP.z; T *= 1. - clamp(.75*(.4+n)*smoothstep(uP.y,uP.y*.7,R), 0., .9); } }
  }
  if (!dead) c += T*sky(normalize(v));
  o = vec4(c*uFade, 1.);
}`,
  // Two substances: linear part J = [[2,1],[-7,-3]] and D = diag(1, rho), with -u^3 so growth saturates.
  // uP = (rho, dt, 1/dx^2, -); uQ.zw = brush position (texture units), or < 0.
  pattern: `#version 300 es
precision highp float; in vec2 uv; out vec4 o; uniform sampler2D uS; uniform int uInit; uniform vec4 uP, uQ;
float h2(vec2 p){ return fract(sin(dot(p, vec2(127.1,311.7)))*43758.5453); }
void main(){
  if (uInit == 1) { o = vec4((h2(uv*917.) - .5)*.12, (h2(uv*613.+3.) - .5)*.12, 0., 1.); return; }
  vec2 e = 1./vec2(textureSize(uS,0)); vec2 a = texture(uS,uv).xy;
  vec2 L = -a + .2*(texture(uS,uv+vec2(e.x,0.)).xy+texture(uS,uv-vec2(e.x,0.)).xy+texture(uS,uv+vec2(0.,e.y)).xy+texture(uS,uv-vec2(0.,e.y)).xy)
    + .05*(texture(uS,uv+e).xy+texture(uS,uv-e).xy+texture(uS,uv+vec2(e.x,-e.y)).xy+texture(uS,uv+vec2(-e.x,e.y)).xy);
  L *= uP.z/.3;
  vec2 b = a + uP.y*vec2(L.x + 2.*a.x + a.y - a.x*a.x*a.x, uP.x*L.y - 7.*a.x - 3.*a.y);
  if (uQ.z >= 0.) { vec2 d = abs(uv-uQ.zw); d = min(d,1.-d); b.x += .25*exp(-dot(d,d)*3000.); }
  o = vec4(clamp(b,-3.,3.), 0., 1.);
}`,
};
