/* The home page's point clouds. Four scroll-driven flythroughs (section.fly) and three small clouds
   you can turn (canvas.orb). Loaded after home.js; the page reads completely without this file.

   Each section.fly holds a .fly-stage with an empty .fly-view and its words, one .beat per stop. The
   words are ordinary page text. With WebGL and motion allowed, this script makes the section taller,
   pins the stage while it scrolls past, and fades each beat in over the part of the flight named in
   its data-at="from to". Under html.still, or on a very short screen, the beats stay stacked and the
   cloud is one still picture above them. Without WebGL the words stand alone.

   What the points are:
   - patrol: one point for each of the 7,341 obligations counted in "The record so far", drawn as 誠,
     then a drawn street in 1860s Kyoto;
   - learn: straight lines a*x + b, each at the height of its worst miss against the calibrated sensor
     in examples/learn-general, then that sensor's contract as a passage with one ring per level;
   - quakes: the 33,889 earthquakes in /assets/quakes.bin, at their reported depths and to scale
     (site/tools/quake_points packs the file);
   - chain: heights 2 to 193 of the captured Iroha chain, once for each node. */
(() => {
  'use strict';
  const root = document.documentElement;
  const moving = root.classList.contains('motion');
  const $ = (s, r = document) => r.querySelector(s);
  const $$ = (s, r = document) => [...r.querySelectorAll(s)];
  const clamp = (v, lo = 0, hi = 1) => Math.min(hi, Math.max(lo, v));
  const mix = (a, b, t) => a + (b - a) * t;
  const ease = (a, b, v) => { const t = clamp((v - a) / (b - a)); return t * t * (3 - 2 * t); };
  const NAV = 60;
  const wait = (ms) => new Promise((done) => setTimeout(done, ms));
  const small = () => innerWidth < 760;
  // The same clouds on every visit
  const random = (seed) => () => {
    seed = (seed + 0x6D2B79F5) | 0;
    let x = Math.imul(seed ^ (seed >>> 15), 1 | seed);
    x = (x + Math.imul(x ^ (x >>> 7), 61 | x)) ^ x;
    return ((x ^ (x >>> 14)) >>> 0) / 4294967296;
  };
  const hex = (s) => [1, 3, 5].map((i) => parseInt(s.slice(i, i + 2), 16));
  const C = {
    hi: hex('#F0323A'), deep: hex('#A3101A'), white: hex('#FFF4EA'), asagi: hex('#22C3D3'), sea: hex('#0B6E7C'),
    amber: hex('#FFB165'), slate: hex('#8290A6'), wood: hex('#9A6A48'), moon: hex('#FFEFD2'), pink: hex('#FFC4CC'),
  };

  /* ------------------------------------------------------------------ points
     A cloud is a list of points: position a, a second position b (what it means is up to the
     scene), colour with alpha, size in world units, and kind + a random fraction. */
  const cloud = (rnd) => {
    const P = [];
    const add = (a, col, alpha, size, kind = 0, b = null, f = rnd()) => { P.push([a, b || a, col, alpha, size, kind + Math.min(0.999, f)]); };
    // Points before keep are always drawn, in order; the rest are shuffled so any prefix is a fair sample
    const pack = (keep = 0) => {
      for (let i = P.length - 1; i > keep; i--) {
        const j = keep + Math.floor(rnd() * (i - keep + 1));
        [P[i], P[j]] = [P[j], P[i]];
      }
      const n = P.length;
      const f = new Float32Array(n * 8);
      const c = new Uint8Array(n * 4);
      P.forEach(([a, b, col, alpha, size, s], i) => {
        f.set([a[0], a[1], a[2], b[0], b[1], b[2], size, s], i * 8);
        c.set([col[0], col[1], col[2], Math.round(clamp(alpha) * 255)], i * 4);
      });
      return { n, keep, f, c };
    };
    return { add, pack, P };
  };

  // Points inside a drawing: draw(ctx, w, h) paints it, and each sample is [x, y, [r, g, b]] with x and
  // y from 0 to 1. Every opaque pixel is equally likely.
  const sample = (w, h, n, rnd, draw) => {
    const cv = document.createElement('canvas');
    cv.width = w;
    cv.height = h;
    const g = cv.getContext('2d', { willReadFrequently: true });
    draw(g, w, h);
    const d = g.getImageData(0, 0, w, h).data;
    const on = [];
    for (let i = 0; i < w * h; i++) if (d[i * 4 + 3] > 127) on.push(i);
    if (!on.length) return [];
    // A shuffled walk over the pixels spreads the points evenly
    const out = [];
    const step = on.length / n;
    for (let k = 0; k < n; k++) {
      const i = on[Math.min(on.length - 1, Math.floor((k + rnd()) * step))];
      out.push([((i % w) + rnd()) / w, (Math.floor(i / w) + rnd()) / h, [d[i * 4], d[i * 4 + 1], d[i * 4 + 2]]]);
    }
    return out;
  };
  // 誠 from the outline in the hero, so no font has to load
  const glyph = $('.home-hero .banner svg path');
  const outline = glyph ? glyph.getAttribute('d') : '';
  const makoto = (g, w, h, colour = '#fff', pad = 0) => {
    if (!outline) return;
    const s = Math.min((w - 2 * pad) / 973, (h - 2 * pad) / 946);
    g.save();
    g.translate((w - 973 * s) / 2, (h - 946 * s) / 2);
    g.scale(s, s);
    g.fillStyle = colour;
    g.fill(new Path2D(outline));
    g.restore();
  };

  /* ------------------------------------------------------------------ camera */
  const sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
  const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
  const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
  const unit = (a) => { const l = Math.hypot(...a) || 1; return a.map((v) => v / l); };
  const view = ({ eye, look, up = [0, 1, 0], fov = 52, shift = [0, 0], sway = 0 }, aspect, px, py) => {
    const f = unit(sub(look, eye));
    const r = unit(cross(f, up));
    const u = cross(r, f);
    // The pointer moves the eye a little, so near points slide over far ones
    const e = eye.map((v, i) => v + r[i] * px * sway - u[i] * py * sway);
    const F = 1 / Math.tan((fov * Math.PI) / 360);
    const n = 0.02;
    const R = r.map((v) => (v * F) / aspect);
    const U = u.map((v) => v * F);
    const row = (v) => [v[0], v[1], v[2], -dot(v, e)];
    const [x, y, z] = [row(R), row(U), row(f)];
    const m = new Float32Array(16);
    for (let c = 0; c < 4; c++) {
      m[c * 4] = x[c] + shift[0] * z[c];
      m[c * 4 + 1] = y[c] + shift[1] * z[c];
      m[c * 4 + 2] = z[c] - (c === 3 ? 2 * n : 0);
      m[c * 4 + 3] = z[c];
    }
    return { m, e, F };
  };
  // Keys are [p, ...numbers]; a smooth curve through them (monotone in p, no overshoot in time)
  const track = (keys) => (p) => {
    let i = 0;
    while (i < keys.length - 2 && p > keys[i + 1][0]) i++;
    const [k0, k1, k2, k3] = [keys[Math.max(0, i - 1)], keys[i], keys[i + 1], keys[Math.min(keys.length - 1, i + 2)]];
    const h = k2[0] - k1[0] || 1;
    const t = clamp((p - k1[0]) / h);
    return k1.slice(1).map((v1, j) => {
      const v2 = k2[j + 1];
      const slope = (a, b, c) => {
        if (a === b || b === c) return 0;
        const l = (b[j + 1] - a[j + 1]) / (b[0] - a[0]);
        const r = (c[j + 1] - b[j + 1]) / (c[0] - b[0]);
        return l * r <= 0 ? 0 : (2 * l * r) / (l + r);
      };
      const m1 = slope(k0, k1, k2) * h;
      const m2 = slope(k1, k2, k3) * h;
      const t2 = t * t;
      const t3 = t2 * t;
      return (2 * t3 - 3 * t2 + 1) * v1 + (t3 - 2 * t2 + t) * m1 + (3 * t2 - 2 * t3) * v2 + (t3 - t2) * m2;
    });
  };

  /* ------------------------------------------------------------------ drawing
     A scene's glsl defines place(col, size), which returns where a point is now and may change its
     colour and size. k and q are eight numbers the scene sets for each frame. */
  const VERT = (glsl) => `precision highp float;
attribute vec3 a;attribute vec3 b;attribute vec2 s;attribute vec4 c;
uniform mat4 m;uniform vec3 e;uniform vec4 k;uniform vec4 q;uniform vec4 z;uniform float t;
varying vec4 v;varying float w;
float ss(float x,float y,float n){float r=clamp((n-x)/(y-x),0.,1.);return r*r*(3.-2.*r);}
${glsl}
void main(){
  vec4 col=c;float size=s.x;
  vec3 p=place(col,size);
  vec4 h=m*vec4(p,1.);
  gl_Position=h;
  float d=max(h.w,.0001);
  float r=size*z.x/d;
  float lim=z.y;
  float over=max(1.,r/lim);
  float dim=min(1.,r/z.w);
  gl_PointSize=clamp(r,z.w,lim);
  float o=col.a*dim*dim/(over*over)*ss(.05,.9,d*z.z);
  v=vec4(col.rgb*o,o*.42);
  w=clamp(1.-r/(lim*.5),0.,.55);
}`;
  const FRAG = `precision mediump float;
varying vec4 v;varying float w;
void main(){
  float r=length(gl_PointCoord-.5)*2.;
  float g=1.-smoothstep(w,1.,r);
  if(g<=0.)discard;
  gl_FragColor=v*g;
}`;
  const painter = async (canvas, def, data) => {
    const gl = canvas.getContext('webgl', { alpha: true, antialias: false, depth: false, premultipliedAlpha: true, powerPreference: 'low-power' });
    if (!gl) return null;
    const shader = (type, src) => {
      const sh = gl.createShader(type);
      gl.shaderSource(sh, src);
      gl.compileShader(sh);
      return sh;
    };
    let U = {};
    const compile = () => {
      const prog = gl.createProgram();
      gl.attachShader(prog, shader(gl.VERTEX_SHADER, VERT(def.glsl)));
      gl.attachShader(prog, shader(gl.FRAGMENT_SHADER, FRAG));
      gl.linkProgram(prog);
      return prog;
    };
    const setup = (prog) => {
      if (!gl.getProgramParameter(prog, gl.LINK_STATUS)) {
        if (!gl.isContextLost()) for (const sh of gl.getAttachedShaders(prog)) console.error(gl.getShaderInfoLog(sh));
        return false;
      }
      gl.useProgram(prog);
      const put = (array, parts, stride) => {
        gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
        gl.bufferData(gl.ARRAY_BUFFER, array, gl.STATIC_DRAW);
        for (const [name, size, type, norm, off] of parts) {
          const at = gl.getAttribLocation(prog, name);
          if (at < 0) continue;
          gl.enableVertexAttribArray(at);
          gl.vertexAttribPointer(at, size, type, norm, stride, off);
        }
      };
      put(data.f, [['a', 3, gl.FLOAT, false, 0], ['b', 3, gl.FLOAT, false, 12], ['s', 2, gl.FLOAT, false, 24]], 32);
      put(data.c, [['c', 4, gl.UNSIGNED_BYTE, true, 0]], 4);
      U = Object.fromEntries(['m', 'e', 'k', 'q', 'z', 't'].map((n) => [n, gl.getUniformLocation(prog, n)]));
      gl.enable(gl.BLEND);
      gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
      return true;
    };
    // Asking for the result too early would hold up the whole page while the driver compiles
    const later = gl.getExtension('KHR_parallel_shader_compile');
    const prog = compile();
    for (let i = 0; later && i < 400 && !gl.getProgramParameter(prog, later.COMPLETION_STATUS_KHR); i++) await wait(25);
    if (!setup(prog)) return null;
    canvas.addEventListener('webglcontextlost', (ev) => ev.preventDefault());
    canvas.addEventListener('webglcontextrestored', () => { if (setup(compile())) canvas.dispatchEvent(new Event('redraw')); });
    return (cam, frame, share, px, py) => {
      const [W, H] = [canvas.width, canvas.height];
      if (gl.isContextLost() || W < 2 || H < 2) return;
      const { m, e, F } = view(cam, W / H, px, py);
      gl.viewport(0, 0, W, H);
      gl.clearColor(0, 0, 0, 0);
      gl.clear(gl.COLOR_BUFFER_BIT);
      gl.uniformMatrix4fv(U.m, false, m);
      gl.uniform3fv(U.e, e);
      gl.uniform4fv(U.k, frame.k || [0, 0, 0, 0]);
      gl.uniform4fv(U.q, frame.q || [0, 0, 0, 0]);
      // Focal length in pixels, largest point, how close a point may come, smallest point
      gl.uniform4f(U.z, (H * F) / 2, H * 0.055, cam.near || 1, Math.max(1, H / 760));
      gl.uniform1f(U.t, frame.t);
      gl.drawArrays(gl.POINTS, 0, Math.max(data.keep, Math.round(data.n * share)));
    };
  };

  /* ------------------------------------------------------------------ patrol */
  const SCENES = {};
  SCENES.patrol = {
    // Points: 1 誠, 2 the patrol, 3 petals, 4 lanterns, 5 cloth; the rest stand still
    glsl: `vec3 place(inout vec4 col,inout float size){
  float kind=floor(s.y),f=fract(s.y);vec3 p=a;
  if(kind==1.){
    float g=ss(f*.45,f*.45+.55,k.x);
    p=mix(a,b,g);
    p.z+=sin(t*.6+f*40.)*.03;
    col.a*=(.55+.45*sin(t*1.7+f*90.)*.4+.3)*mix(.5,1.,g);
  }else if(kind==2.){
    p.z+=k.y;
    p.y+=abs(sin(t*2.6+b.x))*.05;
    p.x+=sin(t*1.3+b.x)*.03;
  }else if(kind==3.){
    p.x+=sin(t*.5+f*30.)*1.4;
    p.y=mod(a.y-t*(.35+f*.4),7.);
    p.z=e.z-mod(a.z+t*.5+e.z,34.);
  }else if(kind==4.){
    p.x+=sin(t*1.1+b.x)*.04*b.y;
    col.a*=.8+.2*sin(t*5.+b.x*3.)*sin(t*3.1+b.x);
  }else if(kind==5.){
    p.z+=sin(b.x*5.-t*3.+a.z)*.16*b.x;
    p.x+=sin(b.x*3.-t*2.2+a.z)*.05*b.x;
  }
  float d=e.z-p.z;
  if(kind!=1.)col.a*=k.z;
  if(kind!=6.&&kind!=7.)col.a*=1.-ss(30.,120.,d)*.84;
  return p;
}`,
    build(lite) {
      const rnd = random(1863);
      const { add, pack } = cloud(rnd);
      const j = (r) => (rnd() - 0.5) * 2 * r;
      const some = lite ? 0.45 : 1;
      // 誠: 317 acceptance, 2,804 Norito and 4,220 services obligations, one point each
      const marks = sample(486, 473, 7341, rnd, (g, w, h) => makoto(g, w, h));
      const order = marks.map((_, i) => i);
      for (let i = order.length - 1; i > 0; i--) { const n = Math.floor(rnd() * (i + 1)); [order[i], order[n]] = [order[n], order[i]]; }
      order.forEach((i, n) => {
        const [x, y] = marks[i];
        const at = [(x - 0.5) * 9.6, 3.3 - (y - 0.5) * 9.3, j(0.42)];
        const th = rnd() * 6.283;
        const far = 7 + rnd() * 16;
        const from = [Math.cos(th) * far, 3.3 + Math.sin(th) * far * 0.7, -4 + rnd() * 16];
        if (n < 317) add(from, C.hi, 1, 0.13, 1, at);
        else if (n < 317 + 2804) add(from, C.pink, 0.95, 0.074, 1, at);
        else add(from, C.white, 0.95, 0.07, 1, at);
      });
      const keep = marks.length;

      // The street runs along -z from -14 to -150, seven metres wide
      const wall = 3.6;
      for (const side of [-1, 1]) {
        let z = -13;
        while (z > -150) {
          const len = 5.5 + rnd() * 4;
          const lit = rnd();
          const glow = lit > 0.42;
          const eave = 2.75 + rnd() * 0.35;
          const top = eave + 1.7 + rnd() * 0.7;
          // Latticed front
          for (let u = 0.3; u < len - 0.3; u += 0.26) {
            for (let y = 0.35; y < 2.35; y += lite ? 0.36 : 0.2) {
              add([side * wall, y + j(0.03), z - u], glow ? C.amber : C.wood, glow ? 0.6 + rnd() * 0.4 : 0.42, 0.044);
              if (glow && rnd() < 0.16 * some) add([side * (wall - 0.4 - rnd() * 1.8), 0.01, z - u], C.amber, 0.3, 0.05);
            }
          }
          // Lower roof, upper floor, and the main roof sloping back from the street
          for (let u = 0; u < len; u += lite ? 0.3 : 0.17) {
            add([side * (wall - 0.62), eave, z - u], C.slate, 0.95, 0.046);
            for (let r = 1; r < 5; r++) if (rnd() < some) add([side * (wall - 0.62 + r * 0.26), eave + r * 0.14, z - u], C.slate, 0.62, 0.042);
            for (let y = eave + 0.8; y < top - 0.25; y += 0.24) if (rnd() < 0.4 * some) add([side * (wall + 0.5), y, z - u], glow && lit > 0.75 ? C.amber : C.wood, 0.5, 0.042);
            add([side * (wall + 0.1), top, z - u], C.slate, 0.95, 0.048);
            for (let r = 1; r < 9; r++) if (rnd() < some * 0.9) add([side * (wall + 0.1 + r * 0.45), top + r * 0.23, z - u], C.slate, 0.62, 0.046);
          }
          // A lantern by the door
          const ph = rnd() * 6;
          const at = [side * (wall - 0.95), 2.02, z - len * (0.3 + rnd() * 0.4)];
          for (let n = 0; n < 120 * some; n++) {
            const y = rnd() * 2 - 1;
            const th = rnd() * 6.283;
            const r = 0.23 * Math.sqrt(1 - y * y * 0.72);
            const band = Math.abs(y) > 0.86;
            add([at[0] + Math.cos(th) * r, at[1] + y * 0.36, at[2] + Math.sin(th) * r], band ? C.slate : rnd() < 0.25 ? C.amber : C.hi, band ? 0.5 : 0.85, 0.046, 4, [ph, 1, 0]);
          }
          add(at, C.hi, 0.1, 1.5, 4, [ph, 1, 0]);
          for (let n = 0; n < 34 * some; n++) add([at[0] + j(0.2) - side * rnd() * 0.5, -0.1 - rnd() * 0.55, at[2] + j(0.3)], C.hi, 0.24, 0.05, 4, [ph, 0.4, 0]);
          z -= len + 0.35;
        }
      }
      // Paving
      for (let n = 0; n < 5200 * some; n++) add([j(wall - 0.25), 0, -10 - rnd() * 140], C.slate, 0.2 + rnd() * 0.3, 0.04);

      // Roofs of the streets behind, seen once the camera rises
      for (const side of [-1, 1]) {
        for (let row = 0; row < 5; row++) {
          let z = -84;
          while (z > -186) {
            const len = 5 + rnd() * 6;
            const x = 11.5 + row * 7.4 + rnd() * 1.2;
            const top = 3.6 + rnd() * 1.4;
            for (let n = 0; n < 150 * some; n++) {
              const r = rnd();
              add([side * (x + (r - 0.5) * 5.4), top + 1.5 - Math.abs(r - 0.5) * 3, z - rnd() * len], C.slate, 0.55, 0.07, 7);
            }
            for (let n = 0; n < 34 * some; n++) add([side * (x + (rnd() - 0.5) * 5), top + 1.5 - 2.6 - rnd() * 1.4, z], rnd() < 0.72 ? C.amber : C.wood, 0.8, 0.07, 7);
            z -= len + 1.2;
          }
        }
      }

      // Troop banners: scarlet, white 誠, white mountains at the hem
      const cloth = sample(90, 330, lite ? 420 : 1000, rnd, (g, w, h) => {
        g.fillStyle = '#E3222B';
        g.fillRect(0, 0, w, h);
        g.fillStyle = '#fff';
        for (let x = 0; x < w; x += 30) { g.beginPath(); g.moveTo(x, h); g.lineTo(x + 15, h - 34); g.lineTo(x + 30, h); g.fill(); }
        g.save();
        g.translate(5, 44);
        makoto(g, 80, 80);
        g.restore();
      });
      for (let i = 0; i < 9; i++) {
        const side = i % 2 ? 1 : -1;
        const z = -21 - i * 13.5;
        const x = side * 2.15;
        for (let y = 0; y < 4.6; y += 0.06) add([x, y, z], C.wood, 0.7, 0.036);
        for (const [u, v, col] of cloth) add([x - side * (0.06 + u * 0.92), 4.45 - v * 3.2, z], col, 0.9, 0.044, 5, [u, 0, 0]);
      }
      // The patrol from behind: asagi haori with the dandara pattern
      const coat = sample(130, 210, lite ? 420 : 900, rnd, (g) => {
        g.fillStyle = '#C9B7A4';
        g.beginPath(); g.arc(65, 24, 12, 0, 7); g.fill();
        g.fillStyle = '#3A4658';
        g.beginPath(); g.arc(65, 19, 13, Math.PI, 0); g.fill();
        g.fillRect(61, 1, 8, 12);
        g.fillStyle = '#22C3D3';
        g.beginPath(); g.moveTo(48, 40); g.lineTo(82, 40); g.lineTo(126, 98); g.lineTo(104, 114); g.lineTo(90, 88); g.lineTo(98, 152); g.lineTo(32, 152); g.lineTo(40, 88); g.lineTo(26, 114); g.lineTo(4, 98); g.fill();
        g.fillStyle = '#fff';
        for (let x = 32; x < 96; x += 11) { g.beginPath(); g.moveTo(x, 152); g.lineTo(x + 5.5, 138); g.lineTo(x + 11, 152); g.fill(); }
        for (const [x, y] of [[8, 96], [16, 101], [24, 106], [102, 106], [110, 101], [118, 96]]) { g.beginPath(); g.moveTo(x - 6, y + 7); g.lineTo(x, y - 8); g.lineTo(x + 7, y + 5); g.fill(); }
        g.save(); g.translate(49, 60); makoto(g, 32, 32); g.restore();
        g.fillStyle = '#59667A';
        g.fillRect(40, 154, 21, 46); g.fillRect(69, 154, 21, 46);
      });
      const file = [[-1.75, 0], [1.7, -0.5], [-1.02, -2.4], [1.06, -2.9], [0.02, -5]];
      for (let i = 0; i < file.length; i++) {
        const [x, z] = file[i];
        for (const [u, v, col] of coat) add([x + (u - 0.5) * 1.1, 1.78 * (1 - v), z + j(0.05)], col, 0.92, 0.034, 2, [i * 1.9, 0, 0]);
        // The last two carry lanterns
        if (i < 2) for (let n = 0; n < 90; n++) add([x + (i ? 0.62 : -0.62) + j(0.11), 0.92 + j(0.17), z + j(0.1)], rnd() < 0.4 ? C.amber : C.hi, 0.95, 0.05, 2, [i * 1.9, 0, 0]);
      }
      for (let y = 0.9; y < 4.7; y += 0.05) add([0.36, y, -5.1], C.wood, 0.9, 0.036, 2, [7.6, 0, 0]);
      for (const [u, v, col] of cloth) add([0.42 + u * 0.95, 4.6 - v * 2.5, -5.1 + Math.sin(u * 5) * 0.1], col, 0.95, 0.04, 2, [7.6, 0, 0]);
      // A five-storey pagoda at the end of the street, and the moon
      const [ox, oz] = [-9, -196];
      for (let s = 0; s < 5; s++) {
        const y = 4 + s * 7.4;
        const half = 8.2 - s * 0.95;
        for (let n = 0; n < 1150 * some; n++) {
          const u = j(1);
          const d = rnd();
          const reach = half * (1.28 - d * 0.62);
          const lift = Math.abs(u) ** 4 * 0.9 * (1 - d);
          const flip = Math.floor(rnd() * 3);
          const at = flip === 0 ? [u * reach, y + 3.2 + d * 2.2 + lift, reach] : [(flip === 1 ? 1 : -1) * reach, y + 3.2 + d * 2.2 + lift, u * reach];
          add([ox + at[0], at[1], oz + at[2]], C.slate, 0.6 + 0.4 * (1 - d), 0.17, 6);
        }
        for (let n = 0; n < 300 * some; n++) add([ox + j(half * 0.62), y + rnd() * 3.2, oz + half * 0.62], rnd() < 0.5 ? C.hi : C.amber, 0.8, 0.16, 6);
      }
      for (let y = 43; y < 56; y += 0.12) add([ox, y, oz], C.slate, 0.8, 0.14, 6);
      for (let n = 0; n < 2100 * some; n++) {
        const r = Math.sqrt(rnd()) * 15;
        const th = rnd() * 6.283;
        add([34 + Math.cos(th) * r, 60 + Math.sin(th) * r, -300], C.moon, 0.62, 0.42, 6);
      }
      add([34, 60, -300], C.moon, 0.16, 62, 6);
      for (let n = 0; n < 420 * some; n++) add([j(190), 24 + rnd() * 130, -300], C.white, 0.2 + rnd() * 0.5, 0.24, 6);
      for (let n = 0; n < (lite ? 90 : 240); n++) add([j(6), rnd() * 7, rnd() * 34], C.pink, 0.8, 0.055, 3);
      return pack(keep);
    },
    path: track([
      //p, eye x, y, z, look x, y, z, shift
      [0, 0, 3.3, 15.5, 0, 3.3, 0, 1],
      [0.27, 0, 3.3, 11, 0, 3.2, -6, 1],
      [0.42, 0, 2.5, -4, 0, 2.1, -24, 0.7],
      [0.62, 0.35, 1.95, -44, 0, 1.9, -64, 0.7],
      [0.82, -0.2, 2.3, -88, -0.6, 3.4, -108, 0.75],
      [1, 0.4, 11.5, -112, 1.5, 17.5, -140, 0.8],
    ]),
    frame(p, enter, t, wide) {
      const [x, y, z, lx, ly, lz, s] = this.path(p);
      const ahead = z - 9.6 - ease(0.78, 1, p) * 10;
      return {
        cam: { eye: [x, y, wide ? z : z + 3.2 * (1 - ease(0.1, 0.36, p))], look: [lx, ly, lz], fov: wide ? 54 : 66, shift: wide ? [0.42 * s, 0] : [0, 0.4 * Math.max(s, 0.5)], sway: 0.35 },
        k: [enter, Math.min(-22, ahead), ease(0.12, 0.34, p), 0],
      };
    },
  };

  /* ------------------------------------------------------------------ learn
     The sensor is examples/learn-general: 2x + 10, plus one for levels 32 to 63 and 192 to 223, minus
     one for 96 to 159. The worst miss of a*x + b over a range of levels is at one of its ends. */
  const RUNS = [[0, 31, 0], [32, 63, 1], [64, 95, 0], [96, 159, -1], [160, 191, 0], [192, 223, 1], [224, 255, 0]];
  const fix = (x) => RUNS.find((r) => x <= r[1])[2];
  const worst = (da, db) => {
    let m = 0;
    for (const [lo, hi, c] of RUNS) m = Math.max(m, Math.abs(da * lo + db - c), Math.abs(da * hi + db - c));
    return m;
  };
  const STEP = 0.3; // world units per sensor level
  const WIDE = 2.1; // world units per level of error
  const levelY = (x) => -7 - x * STEP;
  SCENES.learn = {
    // Points: 1 a line that becomes a ring, 2 the contract's floor, 3 the model, 4 the seal, 5 the best line
    glsl: `vec3 place(inout vec4 col,inout float size){
  float kind=floor(s.y),f=fract(s.y);vec3 p=a;
  float seen=ss(-.02,.02,k.w-(-7.-p.y)/76.5);
  if(kind==1.){
    float g=ss(f*.5,f*.5+.5,k.y);
    float h=a.y/.78;
    vec3 rise=vec3(a.x,a.y*k.x+(1.-k.x)*(-1.5+sin(a.x*1.3+f*6.+t*.3)*.7),a.z);
    p=mix(rise,b,g);
    float ring=exp(-pow((h-q.x)*1.7,2.))*q.y;
    vec3 land=mix(vec3(.10,.72,.80),vec3(.04,.42,.52),ss(1.,8.5,h));
    land=mix(vec3(.86,.98,1.),land,ss(0.,1.6,h));
    float now=ss(-.02,.02,k.w-(-7.-b.y)/76.5);
    vec3 rock=mix(vec3(.62,.60,.58),vec3(1.,.95,.90),now);
    col.rgb=mix(land+ring*vec3(.5,.42,.4),rock,g);
    float land_a=col.a*(.6+ring*.4)*mix(1.,.34,q.z)*mix(.25,1.,k.x);
    col.a=mix(land_a,.5+now*.4,g);
    size*=mix(1.+ring*.5,.72,g);
  }else if(kind==2.){
    col.a*=k.z*(.62+.38*sin(length(a.xz)*1.2-t*1.6));
  }else if(kind==3.){
    float now=ss(-.004,.004,k.w-(-7.-p.y)/76.5);
    col.rgb=mix(vec3(.25,.88,.95),vec3(1.,.20,.22),now);
    float head=exp(-pow((k.w-(-7.-p.y)/76.5)*70.,2.));
    col.rgb+=head;size*=1.+head*1.6;
    col.a*=ss(.25,.8,k.y)*(1.-ss(.0,.5,q.w));
  }else if(kind==4.){
    p=mix(b,a,ss(f*.4,f*.4+.6,q.w));
    col.a*=ss(.35,.8,k.y)*mix(.5,1.,q.w);
  }else if(kind==5.){
    size*=1.+.12*sin(t*2.4);
    col.a*=q.z*(1.-ss(.0,.35,k.y));
  }
  return p;
}`,
    build(lite) {
      const rnd = random(256);
      const { add, pack } = cloud(rnd);
      const j = (r) => (rnd() - 0.5) * 2 * r;
      const [nu, nv] = lite ? [71, 53] : [111, 83];
      let n = 0;
      const land = [];
      for (let i = -nu; i <= nu; i++) {
        for (let k = -nv; k <= nv; k++) {
          const u = i / nu;
          const v = k / nv;
          // Closer lines near the best one: slope 2 ± 1.5, start 10 ± 130
          const h = Math.log2(worst(Math.sign(u) * u * u * 1.5, Math.sign(v) * v * v * 130));
          land.push([u * 12.5, h * 0.78, v * 9.4]);
        }
      }
      for (const at of land) {
        const x = n % 256;
        const th = (Math.floor(n / 256) / Math.floor(land.length / 256)) * 6.2832 + x * 0.11;
        const rough = 1 + j(0.006);
        add(at, C.asagi, 1, 0.052, 1, [fix(x) * WIDE + Math.cos(th) * WIDE * rough, levelY(x), Math.sin(th) * WIDE * rough]);
        n++;
      }
      for (let x = -13; x <= 13; x += lite ? 0.62 : 0.42) for (let z = -10; z <= 10; z += lite ? 0.62 : 0.42) add([x, 0, z], C.white, 0.5, 0.04, 2);
      for (let x = 0; x < 256; x += 0.0625) add([j(0.003), levelY(x), j(0.003)], C.asagi, 0.95, x % 1 ? 0.03 : 0.085, 3);
      const seal = sample(300, 292, lite ? 2200 : 5200, rnd, (g, w, h) => makoto(g, w, h));
      const y = levelY(255) - 9;
      for (const [u, v] of seal) add([(u - 0.5) * 8.2, y + j(0.12), (v - 0.5) * 8], C.hi, 0.95, 0.062, 4, [j(7), y + 5 + j(4), j(7)]);
      add([0, 0, 0], C.white, 1, 0.34, 5);
      add([0, 0, 0], C.asagi, 0.5, 1.5, 5);
      return pack();
    },
    path: track([
      //p, eye x, y, z, look x, y, z, up y, up z, shift
      [0, -13, 11.5, 17, 0, 2.6, 0, 1, 0, 1],
      [0.17, -7, 9.5, 18, 0, 1.8, 0, 1, 0, 1],
      [0.34, 5, 10.5, 15, 0, 1.2, 0, 1, 0, 1],
      [0.5, 2.6, 7.4, 6.2, 0, 0, 0, 0.9, -0.4, 0.8],
      [0.6, 0.25, 3.2, 0.7, 0, -6, 0, 0.2, -1, 0.7],
      [0.66, 0.5, -4, 0.55, 0.1, -24, 0, 0, -1, 0.45],
      [0.86, -0.35, -66, 0.5, 0, -92, 0, 0, -1, 0.45],
      [0.93, 0, -80.5, 0, 0, -93, 0, 0, -1, 0.9],
      [1, 0, -81.5, 0, 0, -93, 0, 0, -1, 1],
    ]),
    frame(p, enter, t, wide) {
      const [x, y, z, lx, ly, lz, uy, uz, s] = this.path(p);
      const pass = clamp((-7 - (y - 5.5)) / 76.5);
      return {
        cam: { eye: [x, wide ? y : y + 5.5 * ease(0.87, 0.95, p), z], look: [lx, ly, lz], up: [0, uy, uz], fov: wide ? 50 : 62, shift: wide ? [0.4 * s, 0] : [0, 0.4 * s], sway: 0.3 },
        k: [ease(0, 0.12, p + enter * 0.1), ease(0.54, 0.65, p), ease(0.13, 0.2, p) * (1 - ease(0.56, 0.62, p)), p < 0.6 ? 0 : p > 0.9 ? 1.05 : pass],
        q: [mix(9.4, 0, ease(0.28, 0.47, p)), ease(0.26, 0.3, p) * (1 - ease(0.47, 0.53, p)), ease(0.44, 0.52, p), ease(0.84, 0.94, p)],
      };
    },
  };

  /* ------------------------------------------------------------------ quakes */
  const R = 10;
  const ball = (lat, lon, r) => {
    const [a, o] = [(lat * Math.PI) / 180, (lon * Math.PI) / 180];
    return [r * Math.cos(a) * Math.sin(o), r * Math.sin(a), r * Math.cos(a) * Math.cos(o)];
  };
  SCENES.quakes = {
    // Points: 0 an earthquake, whose fraction is its place in the catalogue; 1 the grid
    glsl: `vec3 place(inout vec4 col,inout float size){
  float kind=floor(s.y),f=fract(s.y);
  vec3 d=a-e;float len=length(d);vec3 n=d/len;
  float near=-dot(e,n);
  float off=dot(e,e)-near*near;
  float hid=step(0.,near)*step(near,len-.6)*step(off,86.);
  col.a*=1.-hid*k.x*.93;
  size*=k.y;
  if(kind==0.){
    float on=exp(-pow((fract(t*.045)-f)*70.,2.));
    col.rgb+=on*.6;size*=1.+on*1.7*k.z;col.a=min(1.,col.a*(.62+on));
  }else{col.a*=k.w;}
  return a;
}`,
    async build(lite) {
      const r = await fetch('/assets/quakes.bin');
      if (!r.ok) throw new Error(`quakes.bin: ${r.status}`);
      const words = new Uint16Array(await r.arrayBuffer());
      const rnd = random(7);
      const { add, pack } = cloud(rnd);
      const total = Math.floor(words.length / 3);
      for (let i = 0; i < total; i++) {
        const lon = (words[i * 3] / 65535) * 360 - 180;
        const lat = (words[i * 3 + 1] / 65535) * 180 - 90;
        const km = words[i * 3 + 2] & 1023;
        const mag = (words[i * 3 + 2] >> 10) / 10; // above 4.8
        const col = km < 70 ? C.white : km < 300 ? C.hi : C.asagi;
        add(ball(lat, lon, R * (1 - km / 6371)), col, km < 70 ? 0.6 : 0.9, 0.05 + mag * 0.045, 0, null, i / total);
      }
      for (let lat = -75; lat <= 75; lat += 15) for (let lon = 0; lon < 360; lon += (lite ? 2.4 : 1.5) / Math.cos((lat * Math.PI) / 180)) add(ball(lat, lon, R), C.slate, 0.3, 0.03, 1);
      for (let lon = 0; lon < 360; lon += 15) for (let lat = -75; lat <= 75; lat += lite ? 2.4 : 1.5) add(ball(lat, lon, R), C.slate, 0.3, 0.03, 1);
      return pack(total);
    },
    // Out over the Pacific, down to Tonga, under the sea floor and north along the sinking plate
    path: track([
      //p, eye lat, lon, radius, look lat, lon, radius, shift, size
      [0, 14, 128, 31, 0, 128, 0.5, 1, 1],
      [0.26, -4, 168, 27, -4, 168, 1, 1, 1],
      [0.46, -38, 186, 14.2, -22, 181, 9.6, 0.85, 0.55],
      [0.6, -36.5, 183.4, 10.1, -23, 180.6, 9.5, 0.85, 0.3],
      [0.8, -30, 181.6, 9.62, -17, 180.2, 9.45, 0.7, 0.24],
      [1, -25.5, 181.4, 9.56, -15, 179.8, 9.4, 0.7, 0.22],
    ]),
    frame(p, enter, t, wide) {
      const [la, lo, r, lb, lp, s, sh, size] = this.path(p);
      const eye = ball(la, lo, wide ? r : r * mix(1.28, 1, ease(0.12, 0.42, p)));
      const deep = ease(0.3, 0.5, p);
      return {
        cam: { eye, look: ball(lb, lp, s), up: deep ? unit([0, 1, 0].map((v, i) => mix(v, unit(eye)[i], deep))) : [0, 1, 0], fov: wide ? 46 : 58, shift: wide ? [0.44 * sh, 0] : [0, 0.42 * sh], sway: mix(1.2, 0.05, deep), near: mix(1, 5, deep) },
        k: [1 - ease(0.48, 0.58, p), size, mix(1, 0.5, deep), mix(0.8, 0.35, deep)],
      };
    },
  };

  /* ------------------------------------------------------------------ chain
     One strand per node and one rung per block: heights 2 to 193. A rung lights as its receipt is
     compared. */
  const GAP = 1.7;
  SCENES.chain = {
    glsl: `vec3 place(inout vec4 col,inout float size){
  float kind=floor(s.y),f=fract(s.y);vec3 p=a;
  float done=ss(-.8,.8,b.x-k.x);
  float head=exp(-pow((b.x-k.x)*.55,2.));
  if(kind==1.){col.a*=mix(.05,.95,done);size*=1.+head;}
  else if(kind==0.){col.a*=mix(.42,1.,done);col.rgb+=head*.35;}
  float ang=k.y+p.z*.004;
  p.xy=mat2(cos(ang),sin(ang),-sin(ang),cos(ang))*p.xy;
  float d=e.z-p.z;
  size*=mix(1.15,3.4,k.z);
  col.a*=mix(1.-ss(40.,190.,d),1.,k.z);
  return p;
}`,
    build(lite) {
      const rnd = random(193);
      const { add, pack } = cloud(rnd);
      const j = (r) => (rnd() - 0.5) * 2 * r;
      const side = lite ? 4 : 7;
      for (let i = 0; i < 192; i++) {
        const th = i * 0.21;
        const z = -i * GAP;
        [[0, C.hi], [Math.PI, C.white]].forEach(([o, col]) => {
          const [x, y] = [Math.cos(th + o) * 2.7, Math.sin(th + o) * 2.7];
          // A block: the edges of a cube
          const h = 0.36;
          for (let ax = 0; ax < 3; ax++) for (const u of [-h, h]) for (const v of [-h, h]) for (let s = 0; s < side; s++) {
            const at = [0, 0, 0];
            at[ax] = mix(-h, h, s / (side - 1));
            at[(ax + 1) % 3] = u;
            at[(ax + 2) % 3] = v;
            add([x + at[0], y + at[1], z + at[2]], col, 0.8, 0.05, 0, [z, 0, 0]);
          }
          for (let n = 0; n < (lite ? 5 : 12); n++) add([x + j(0.28), y + j(0.28), z + j(0.28)], col, 0.34, 0.07, 0, [z, 0, 0]);
          // The link to the parent block
          for (let s = 1; s < 7; s++) {
            const q = th + o + (s / 7) * 0.21;
            add([Math.cos(q) * 2.7, Math.sin(q) * 2.7, z - (s / 7) * GAP], col, 0.4, 0.034, 0, [z, 0, 0]);
          }
        });
        for (let s = 1; s < (lite ? 14 : 26); s++) {
          const r = mix(2.25, -2.25, s / (lite ? 14 : 26));
          add([Math.cos(th) * r, Math.sin(th) * r, z], C.amber, 0.8, 0.042, 1, [z, 0, 0]);
        }
      }
      for (let n = 0; n < (lite ? 500 : 1400); n++) {
        const th = rnd() * 6.283;
        const r = 7 + rnd() * 26;
        add([Math.cos(th) * r, Math.sin(th) * r, -rnd() * 340], C.slate, 0.34, 0.06, 2, [0, 0, 0]);
      }
      return pack();
    },
    path: track([
      [0, -8.4, 3.6, 9.5, 0, 0, -9, 1],
      [0.26, -1.4, 0.9, 5, 0, 0, -16, 0.95],
      [0.72, 0.3, 0.2, -222, 0, 0, -246, 0.75],
      [0.88, 30, 15, -286, 0, 0, -215, 0.7],
      [1, 46, 26, -318, 0, -3, -190, 0.8],
    ]),
    frame(p, enter, t, wide) {
      const [x, y, z, lx, ly, lz, s] = this.path(p);
      const out = ease(0.72, 0.86, p);
      return {
        cam: { eye: [x, y, z], look: [lx, ly, lz], fov: wide ? 54 : 68, shift: wide ? [0.42 * s, 0] : [0, 0.4 * s], sway: 0.5 },
        k: [out > 0.5 ? -400 : z - 9, t * 0.05, out, 0],
      };
    },
  };

  /* ------------------------------------------------------------------ the stage */
  const pointer = { x: 0, y: 0, tx: 0, ty: 0 };
  if (moving) {
    addEventListener('pointermove', (ev) => {
      if (ev.pointerType === 'touch') return;
      pointer.tx = (ev.clientX / innerWidth) * 2 - 1;
      pointer.ty = (ev.clientY / innerHeight) * 2 - 1;
    }, { passive: true });
  }
  // Starts the words at once and returns load(), which builds the cloud when the reader comes near
  const flight = (host, def) => {
    const stage = $('.fly-stage', host);
    const box = $('.fly-view', host);
    const beats = $$('.beat', host).map((el) => {
      const [from, to] = (el.dataset.at || '0 1').split(' ').map(Number);
      return { el, from, to };
    });
    const canvas = document.createElement('canvas');
    canvas.setAttribute('aria-hidden', 'true');
    let draw = null;

    let pinned = false;
    let ratio = 1;
    let share = 1;
    const cap = () => Math.min(devicePixelRatio || 1, small() ? 1.5 : 1.75);
    const fit = () => {
      const s = cap() * ratio;
      const [w, h] = [Math.max(1, Math.round(box.clientWidth * s)), Math.max(1, Math.round(box.clientHeight * s))];
      if (canvas.width !== w || canvas.height !== h) {
        canvas.width = w;
        canvas.height = h;
      }
    };
    const still = parseFloat(host.dataset.still || '.5');
    const shot = () => {
      if (!draw) return;
      fit();
      const f = def.frame(still, 1, 6, box.clientWidth >= 760);
      draw({ ...f.cam, shift: [0, 0] }, { ...f, t: 6 }, 1, 0, 0);
      canvas.classList.add('drawn');
    };
    const place = () => {
      const pin = moving && innerHeight >= 560;
      host.classList.toggle('on', pin);
      host.classList.toggle('flat', !pin);
      if (pin !== pinned) {
        pinned = pin;
        if (!pin) for (const b of beats) { b.el.style.cssText = ''; b.el.classList.remove('off'); }
      }
      if (!pin) shot();
      else if (vis) { fit(); kick(); } else rest();
    };

    // Where the reader is: p along the flight, enter as the stage comes up the screen
    const where = () => {
      const r = host.getBoundingClientRect();
      return { p: clamp((NAV - r.top) / Math.max(1, r.height - stage.offsetHeight)), enter: clamp(1 - (r.top - NAV) / innerHeight) };
    };
    const lit = (p) => {
      for (const b of beats) {
        const fade = 0.03;
        const o = (b.from <= 0 ? 1 : ease(b.from, b.from + fade, p)) * (b.to >= 1 ? 1 : 1 - ease(b.to - fade, b.to, p));
        const drift = (p - (Math.max(0, b.from) + Math.min(1, b.to)) / 2) / Math.max(0.05, b.to - b.from);
        b.el.style.setProperty('--o', o.toFixed(3));
        b.el.style.setProperty('--y', `${(-drift * 56).toFixed(1)}px`);
        b.el.classList.toggle('off', o < 0.35);
      }
    };
    let vis = false;
    let raf = 0;
    let last = 0;
    let p = -1;
    let enter = 0;
    let clock = 0;
    let slow = 0;
    const loop = (now) => {
      raf = 0;
      if (!vis || !pinned || document.hidden) { last = 0; return; }
      raf = requestAnimationFrame(loop);
      const dt = last ? Math.min(80, now - last) : 16;
      // A device that cannot keep up gets fewer pixels, then fewer points
      if (last) slow = now - last > 30 ? slow + 1 : Math.max(0, slow - 0.5);
      if (slow > 40) {
        slow = 0;
        if (ratio > 0.6) { ratio *= 0.78; fit(); } else share = Math.max(0.4, share * 0.8);
      }
      last = now;
      clock += dt / 1000;
      const w = where();
      const a = 1 - Math.exp(-dt / 130);
      if (p < 0) { p = w.p; enter = w.enter; }
      p += (w.p - p) * a;
      enter += (w.enter - enter) * a;
      pointer.x += (pointer.tx - pointer.x) * a * 0.5;
      pointer.y += (pointer.ty - pointer.y) * a * 0.5;
      paint();
    };
    const paint = () => {
      lit(p);
      if (!draw) return;
      const f = def.frame(p, enter, clock, box.clientWidth >= 760);
      draw(f.cam, { ...f, t: clock }, share, pointer.x, pointer.y);
      canvas.classList.add('drawn');
    };
    // Off screen, hold the picture and words for the end the reader will come in by. The browser can
    // scroll faster than the page redraws, and this is what shows until the page catches up.
    const rest = () => {
      if (!pinned) return;
      p = where().p;
      enter = 1;
      fit();
      paint();
      p = -1;
    };
    const kick = () => { if (!raf && vis && pinned) raf = requestAnimationFrame(loop); };
    // Several changes can arrive together, and only the last one is still true
    new IntersectionObserver((seen) => {
      vis = seen[seen.length - 1].isIntersecting;
      if (vis) kick(); else rest();
    }, { rootMargin: '25% 0px' }).observe(host);
    canvas.addEventListener('redraw', place);
    document.addEventListener('visibilitychange', kick);
    // A link inside a beat that has not faded in yet: go to where it is shown
    for (const b of beats) {
      b.el.addEventListener('focusin', () => {
        if (!pinned || !b.el.classList.contains('off')) return;
        const at = clamp((Math.max(0, b.from) + Math.min(1, b.to)) / 2);
        const top = host.getBoundingClientRect().top + scrollY - NAV;
        scrollTo({ top: top + at * (host.offsetHeight - stage.offsetHeight), behavior: 'instant' });
      });
    }
    let queued = 0;
    new ResizeObserver(() => {
      cancelAnimationFrame(queued);
      queued = requestAnimationFrame(place);
    }).observe(box);
    addEventListener('resize', place);
    place();
    return async () => {
      const data = await def.build(small());
      draw = await painter(canvas, def, data);
      if (!draw) throw new Error(`${host.id}: no WebGL program`);
      box.append(canvas);
      place();
    };
  };

  const flights = $$('.fly').filter((h) => SCENES[h.dataset.fly]);
  if (flights.length) {
    // Pinned sections are tall. Set every height before the reader gets there, so a link to a place
    // further down lands on it, and build each cloud as it comes near.
    const gl = document.createElement('canvas').getContext('webgl');
    if (gl) {
      const lose = gl.getExtension('WEBGL_lose_context');
      if (lose) lose.loseContext();
      const pin = moving && innerHeight >= 560;
      for (const h of flights) h.classList.add(pin ? 'on' : 'flat');
      const loads = new Map(flights.map((h) => [h, flight(h, SCENES[h.dataset.fly])]));
      if (pin && location.hash.length > 1) {
        const to = document.getElementById(decodeURIComponent(location.hash.slice(1)));
        if (to) to.scrollIntoView({ behavior: 'instant' });
      }
      const started = new Map();
      const load = (h) => {
        // Without its cloud a flight keeps its words
        if (!started.has(h)) started.set(h, loads.get(h)().catch((err) => console.error(err)));
        return started.get(h);
      };
      const near = new IntersectionObserver((entries) => {
        for (const ev of entries) {
          if (!ev.isIntersecting) continue;
          near.unobserve(ev.target);
          load(ev.target);
        }
      }, { rootMargin: '250% 0px' });
      // The first cloud waits for a scroll or a quiet moment, so it never competes with the hero's entrance
      let begun = false;
      const begin = () => {
        if (begun) return;
        begun = true;
        for (const h of flights) near.observe(h);
        if (navigator.connection && navigator.connection.saveData) return;
        // Then the rest, one at a time, so each is ready before the reader reaches it
        (async () => {
          await wait(400);
          for (const h of flights) {
            await load(h);
            await new Promise((done) => (window.requestIdleCallback || setTimeout)(done, { timeout: 500 }));
          }
        })();
      };
      if (scrollY > 40 || location.hash) begin();
      else {
        addEventListener('scroll', begin, { once: true, passive: true });
        setTimeout(() => (window.requestIdleCallback || setTimeout)(begin, { timeout: 3000 }), 3000);
      }
    }
  }

  /* ------------------------------------------------------------------ small clouds you can turn
     Drawn with a 2D canvas. Each has a few thousand points in a box from -1 to 1. */
  const ORBS = {
    // examples/learn-radial, frame::classify: 1 between two fourth-power curves, 0 elsewhere. The marks
    // are the 37 byte pairs Learn asked about, from the learn.json of a run with --probes 48.
    rings(rnd, probes) {
      const f = (x, y) => { const v = (x - 104) ** 4 + (y - 142) ** 4; return v > 3111696 && v <= 59969536 ? 1 : 0; };
      const P = [];
      const at = (x, y) => [(x - 127.5) / 132, f(x, y) ? 0.26 : -0.26, (y - 127.5) / 132];
      for (let x = 0; x < 256; x += 5) for (let y = 0; y < 256; y += 5) P.push([...at(x, y), f(x, y) ? '#7FE3EC' : '#2E7C88', 1.5]);
      for (const [x, y] of probes) { const q = at(x, y); P.push([q[0], q[1] + 0.04, q[2], '#FF4048', 4.6]); }
      return P;
    },
    // examples/learn-quadratic, the growth loop: the value after i steps for input x
    growth(rnd) {
      const v = (i, x) => 1.5 * i * (i - 1) - 2 * i * x + 5 * i + 5 * x + 7;
      const P = [];
      const at = (i, x) => [i / 15 - 0.8, v(i, x) / 800 - 0.42, x / 15 - 0.8];
      for (let i = 0; i <= 24; i += 0.5) for (let x = 0; x <= 24; x += 0.5) P.push([...at(i, x), i < 3.1 ? '#BFF3F8' : '#2E9AA8', 1.4]);
      for (let i = 0; i <= 3; i++) P.push([...at(i, 12), '#FF4048', 5]);
      for (let i = 3; i <= 24; i += 0.25) P.push([...at(i, 12), '#FF8C84', 2]);
      return P;
    },
    // A drawn network: messages reach the root from up to eight hops away
    hops(rnd) {
      const P = [];
      const shells = [[[0, 0, 0]]];
      for (let h = 1; h <= 8; h++) {
        const ring = [];
        const n = 3 + h * 2;
        for (let i = 0; i < n; i++) {
          const y = 1 - (2 * (i + 0.5)) / n;
          const th = i * 2.399 + h * 1.7;
          const r = h * 0.12;
          const c = Math.sqrt(1 - y * y);
          ring.push([Math.cos(th) * c * r, y * r, Math.sin(th) * c * r]);
        }
        shells.push(ring);
      }
      shells.forEach((ring, h) => ring.forEach((v) => {
        P.push([...v, h ? '#BFF3F8' : '#FF4048', h ? 3.2 : 8, h]);
        if (!h) return;
        const to = shells[h - 1].reduce((m, w) => (Math.hypot(...sub(v, w)) < Math.hypot(...sub(v, m)) ? w : m));
        for (let s = 1; s < 11; s++) P.push([mix(v[0], to[0], s / 11), mix(v[1], to[1], s / 11), mix(v[2], to[2], s / 11), '#2E9AA8', 1.3, h - s / 11]);
      }));
      return P;
    },
  };
  for (const cv of $$('canvas.orb')) {
    const make = ORBS[cv.dataset.orb];
    const g = cv.getContext('2d');
    if (!make || !g) continue;
    let P = null;
    let yaw = 0.7;
    let tilt = 0.5;
    let spin = 0.22;
    let held = null;
    let vis = false;
    let raf = 0;
    let last = 0;
    let clock = 0;
    const draw = () => {
      if (!P) P = make(random(11), JSON.parse(cv.dataset.probes || '[]')).map((p) => ({ x: p[0], y: p[1], z: p[2], col: p[3], s: p[4], h: p[5] }));
      const dpr = Math.min(2, devicePixelRatio || 1);
      const [w, h] = [cv.clientWidth, cv.clientHeight];
      if (!w || !h) return;
      if (cv.width !== Math.round(w * dpr) || cv.height !== Math.round(h * dpr)) {
        cv.width = Math.round(w * dpr);
        cv.height = Math.round(h * dpr);
      }
      g.setTransform(dpr, 0, 0, dpr, 0, 0);
      g.clearRect(0, 0, w, h);
      const [cy, sy, ct, st] = [Math.cos(yaw), Math.sin(yaw), Math.cos(tilt), Math.sin(tilt)];
      const f = Math.min(w, h * 1.5) * 1.05;
      const wave = 9 - ((clock * 2.2) % 11);
      for (const p of P) {
        const x = p.x * cy - p.z * sy;
        const z0 = p.x * sy + p.z * cy;
        const y = p.y * ct - z0 * st;
        const z = p.y * st + z0 * ct;
        const d = 3.1 - z;
        const on = p.h == null ? 0 : Math.max(0, 1 - Math.abs(p.h - wave) * 1.6);
        const r = (p.s * (1 + on) * 2.6) / d;
        g.globalAlpha = clamp(0.36 + (z + 1) * 0.36 + on * 0.5);
        g.fillStyle = on > 0.3 ? '#FF8C84' : p.col;
        const [sx, sz] = [w / 2 + (x * f) / d, h / 2 - (y * f) / d];
        if (r < 2) g.fillRect(sx - r / 2, sz - r / 2, r, r);
        else { g.beginPath(); g.arc(sx, sz, r / 2, 0, 6.3); g.fill(); }
      }
      g.globalAlpha = 1;
    };
    const loop = (now) => {
      raf = 0;
      if (!vis || document.hidden) { last = 0; return; }
      raf = requestAnimationFrame(loop);
      if (last && now - last < 30) return;
      const dt = last ? Math.min(100, now - last) / 1000 : 0.03;
      last = now;
      clock += dt;
      if (!held) {
        yaw += spin * dt;
        spin += (0.22 - spin) * Math.min(1, dt * 1.5);
      }
      draw();
    };
    const kick = () => { if (moving && !raf && vis) raf = requestAnimationFrame(loop); };
    new IntersectionObserver((seen) => {
      vis = seen[seen.length - 1].isIntersecting;
      if (vis) { if (moving) kick(); else draw(); }
    }).observe(cv);
    document.addEventListener('visibilitychange', kick);
    new ResizeObserver(() => { if (vis) draw(); }).observe(cv);
    cv.addEventListener('pointerdown', (ev) => {
      held = { x: ev.clientX, y: ev.clientY, t: performance.now() };
      cv.setPointerCapture(ev.pointerId);
      cv.classList.add('held');
    });
    cv.addEventListener('pointermove', (ev) => {
      if (!held) return;
      const dx = ev.clientX - held.x;
      const now = performance.now();
      yaw += dx * 0.01;
      tilt = clamp(tilt + (ev.clientY - held.y) * 0.008, -0.2, 1.4);
      spin = clamp((dx * 0.01 * 1000) / Math.max(8, now - held.t), -4, 4);
      held = { x: ev.clientX, y: ev.clientY, t: now };
      if (!moving) draw();
    });
    const drop = () => { held = null; cv.classList.remove('held'); };
    cv.addEventListener('pointerup', drop);
    cv.addEventListener('pointercancel', drop);
  }
})();
