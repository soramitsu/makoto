/* The home page's own parts, loaded after motion.js: the folds in the hero's cloth, the proof card
   you can break, the scroll of house rules and the Makoto Learn search. The page reads completely
   without this file; the controls it wires are hidden until then. */
(() => {
  'use strict';
  const root = document.documentElement;
  const moving = root.classList.contains('motion');
  const $ = (s, r = document) => r.querySelector(s);
  const $$ = (s, r = document) => [...r.querySelectorAll(s)];
  const safe = (f) => { try { f(); } catch (e) { console.error(e); } };
  const seen = (el, fn, threshold = 0.3) => {
    const io = new IntersectionObserver((es) => {
      if (!es.some((e) => e.isIntersecting)) return;
      io.disconnect();
      fn();
    }, { threshold });
    io.observe(el);
  };

  /* ------------------------------------------------------------------ the cloth
     One full-screen triangle. Folds run from the pole at the left and deepen toward the free edge,
     so the text on the left keeps its contrast. A pointer moving fast is a gust. Drawn at half
     size, thirty times a second, only while the hero is on screen; one still frame under .still. */
  const cloth = () => safe(() => {
    const hero = $('.home-hero');
    const fx = hero && $('.hero-fx', hero);
    if (!fx) return;
    const canvas = document.createElement('canvas');
    canvas.className = 'cloth';
    canvas.setAttribute('aria-hidden', 'true');
    const gl = canvas.getContext('webgl', { alpha: true, antialias: false, premultipliedAlpha: true, powerPreference: 'low-power' });
    if (!gl) return;
    const shader = (type, src) => {
      const s = gl.createShader(type);
      gl.shaderSource(s, src);
      gl.compileShader(s);
      return s;
    };
    const prog = gl.createProgram();
    gl.attachShader(prog, shader(gl.VERTEX_SHADER, 'attribute vec2 p;void main(){gl_Position=vec4(p,0.,1.);}'));
    gl.attachShader(prog, shader(gl.FRAGMENT_SHADER, `precision highp float;
uniform vec2 r;uniform float t;uniform float g;
void main(){
  vec2 u=gl_FragCoord.xy/r;
  float x=u.x*r.x/r.y,y=1.-u.y;
  float free=smoothstep(-.05,.95,u.x);
  float bend=.55*sin(y*2.4+t*.55)+.28*sin(y*5.1-t*.8+x*.7);
  float a=x*3.6+bend+y*1.15-t*(1.05+g*.5);
  float fold=.58*sin(a)+.27*sin(a*2.07+1.3+bend)+.15*sin(a*.47-t*.35);
  float lit=fold*free*(1.+g*.55);
  float crest=pow(max(0.,fold),3.)*free*.10;
  float hi=max(0.,lit)*.10+crest;
  float lo=max(0.,-lit)*.36;
  gl_FragColor=vec4(vec3(1.,.80,.76)*hi+vec3(.20,0.,.02)*lo,hi+lo);
}`));
    gl.linkProgram(prog);
    if (!gl.getProgramParameter(prog, gl.LINK_STATUS)) return;
    gl.useProgram(prog);
    gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
    gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 3, -1, -1, 3]), gl.STATIC_DRAW);
    const p = gl.getAttribLocation(prog, 'p');
    gl.enableVertexAttribArray(p);
    gl.vertexAttribPointer(p, 2, gl.FLOAT, false, 0, 0);
    const U = (n) => gl.getUniformLocation(prog, n);
    const [ur, ut, ug] = [U('r'), U('t'), U('g')];
    fx.prepend(canvas);

    let gust = 0;
    let clock = 4;
    const draw = () => {
      gl.viewport(0, 0, canvas.width, canvas.height);
      gl.uniform2f(ur, canvas.width, canvas.height);
      gl.uniform1f(ut, clock);
      gl.uniform1f(ug, gust);
      gl.drawArrays(gl.TRIANGLES, 0, 3);
    };
    new ResizeObserver(() => {
      canvas.width = Math.max(1, Math.round(canvas.clientWidth / 2));
      canvas.height = Math.max(1, Math.round(canvas.clientHeight / 2));
      draw();
    }).observe(canvas);
    canvas.classList.add('on');
    if (!moving) return;

    let vis = true;
    let raf = 0;
    let last = 0;
    const loop = (now) => {
      raf = 0;
      if (!vis || document.hidden) { last = 0; return; }
      raf = requestAnimationFrame(loop);
      if (last && now - last < 32) return;
      const dt = last ? Math.min(100, now - last) / 1000 : 0.03;
      last = now;
      clock += dt * (1 + gust * 0.6);
      gust *= Math.exp(-dt / 0.9);
      draw();
    };
    const start = () => { if (!raf) raf = requestAnimationFrame(loop); };
    new IntersectionObserver(([e]) => { vis = e.isIntersecting; if (vis) start(); }).observe(hero);
    document.addEventListener('visibilitychange', start);
    let px = null;
    hero.addEventListener('pointermove', (e) => {
      if (px != null) gust = Math.min(1.4, gust + Math.abs(e.clientX - px) / 900);
      px = e.clientX;
    }, { passive: true });
    hero.addEventListener('makoto:cut', () => { gust = 1.4; });
  });
  // Compiling a shader can hold the page up, so the words and the 誠 arrive first
  const settle = () => setTimeout(() => (window.requestIdleCallback || setTimeout)(cloth, { timeout: 1500 }), moving ? 1200 : 0);
  if (document.readyState === 'complete') settle(); else addEventListener('load', settle, { once: true });

  /* ------------------------------------------------------------------ the proof card */
  safe(() => {
    const card = $('.home-hero .proof-card');
    const box = card && $('.pc-try', card);
    if (!box) return;
    const op = $('.pc-op', card);
    const seal = $('.pc-seal', card);
    const good = [$('.pc-count', card), $('.pc-ok', card)];
    const bad = [$('.pc-bad', card), $('.pc-no', card)];
    const replay = $('.pc-replay', card);
    let state = 'ok';
    const set = (next) => {
      if (next === state) return;
      state = next;
      const bug = state === 'bug';
      card.dataset.state = state;
      op.textContent = bug ? '<=' : '>=';
      seal.textContent = bug ? '否' : '誠';
      for (const e of good) e.hidden = bug;
      for (const e of bad) e.hidden = !bug;
      for (const b of $$('button', box)) b.setAttribute('aria-pressed', String(b.dataset.pc === state));
      card.classList.remove('cut');
      if (!moving) return;
      if (bug) {
        card.classList.remove('pc-play');
        void card.offsetWidth;
        card.classList.add('cut');
        card.dispatchEvent(new Event('makoto:cut', { bubbles: true }));
      } else if (replay) replay.click();
    };
    box.addEventListener('click', (e) => {
      const b = e.target.closest('[data-pc]');
      if (b) set(b.dataset.pc);
    });
    // Replaying the check always replays the version that passes
    if (replay) replay.addEventListener('click', () => set('ok'));
    box.hidden = false;
  });

  /* ------------------------------------------------------------------ the scroll unrolls */
  safe(() => {
    const scroll = $('.hatto');
    if (!scroll) return;
    $$('li', scroll).forEach((li, i) => li.style.setProperty('--i', i));
    if (moving) seen(scroll, () => scroll.classList.add('in'), 0.01);
    else scroll.classList.add('in');
  });

  /* ------------------------------------------------------------------ four calls */
  safe(() => {
    const fig = $('.hunt');
    if (!fig || !moving) return;
    const points = $$('.h-p', fig);
    const calls = $$('.hunt-calls li', fig);
    const guess = $('.h-guess', fig);
    const again = $('.hunt-replay', fig);
    let timers = [];
    const play = () => {
      timers.forEach(clearTimeout);
      for (const e of [...points, ...calls, guess]) e.classList.remove('on');
      fig.classList.add('run');
      const at = (ms, f) => timers.push(setTimeout(f, ms));
      timers = [];
      [350, 1150, 1950, 3750].forEach((ms, k) => at(ms, () => {
        points[k].classList.add('on');
        calls[k].classList.add('on');
      }));
      at(2650, () => guess.classList.add('on'));
    };
    again.hidden = false;
    again.addEventListener('click', play);
    seen(fig, play, 0.45);
  });
})();
