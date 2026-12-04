/* Motion for makoto-lang.org and kamotsu.io.

   Both sites carry identical copies of this file and of motion.css. Edit one, then copy it to the
   other site's assets/ directory.

   The pages are complete without it. A line in each home page's <head> marks <html> with .motion,
   or with .still when the reader has asked the system for reduced motion, and names the site in
   data-site. This script then:
   - builds the hero: the kanji becomes an extruded slab that turns toward the pointer and tips
     back as the page scrolls, the dandara hem rises into place, and sakura petals drift
     (makoto-lang.org) or cargo crates float around the kanji (kamotsu.io);
   - reveals sections as they enter the viewport, counts the figures up, types the terminal
     transcripts and draws the chart, the route and the roadmaps;
   - adds scroll parallax to large background kanji, a marquee of names that runs with the
     scroll, tilt and a foil glare on the Ofuda, magnetic buttons and a reading-progress line.
   Under .still it builds only the static parts (the slab at rest, the crates, the marquee and
   the background kanji) and starts nothing that moves. The hidden "before" states
   apply only under html.ready, which this script sets once it is observing the page, so nothing
   stays hidden if the script fails; motion.css also shows the hero after 2.5 s on its own.

   Everything is found by the pages' existing class names, so the HTML carries no motion markup. */
(() => {
  'use strict';
  const root = document.documentElement;
  const moving = root.classList.contains('motion');
  const site = root.dataset.site === 'kamotsu' ? 'kamotsu' : 'makoto';
  const fine = matchMedia('(hover: hover) and (pointer: fine)').matches;
  const wide = matchMedia('(min-width: 901px)');
  const $ = (s, r = document) => r.querySelector(s);
  const $$ = (s, r = document) => [...r.querySelectorAll(s)];
  const clamp = (v, lo, hi) => Math.min(hi, Math.max(lo, v));
  const wait = (ms) => new Promise((r) => setTimeout(r, ms));
  const make = (tag, cls, text) => {
    const e = document.createElement(tag);
    if (cls) e.className = cls;
    if (text != null) e.textContent = text;
    return e;
  };
  const decor = (e) => {
    e.setAttribute('aria-hidden', 'true');
    return e;
  };
  const mix = (a, b, t) => {
    const ch = (s) => {
      const x = parseInt(a.slice(s, s + 2), 16);
      return Math.round(x + (parseInt(b.slice(s, s + 2), 16) - x) * t);
    };
    return `rgb(${ch(1)} ${ch(3)} ${ch(5)})`;
  };

  /* ------------------------------------------------------------------ frame loop
     One requestAnimationFrame loop. It runs while the hero or a marquee is on screen, and for a
     frame after each scroll or resize; otherwise it stops. */
  const parallax = []; // {el, k, ref?, sink?}: translate = depth × distance
  const each = []; // per-frame work; returns true to keep the loop running
  let raf = 0;
  let lastT = 0;
  let scrolled = true;
  let lastY = scrollY;
  let vel = 0; // smoothed scroll velocity, px/s
  const kick = () => {
    if (!raf) raf = requestAnimationFrame(frame);
  };
  function frame(t) {
    raf = 0;
    const dt = lastT ? Math.min(64, t - lastT) : 16.7;
    lastT = t;
    const y = scrollY;
    vel += ((y - lastY) / dt * 1000 - vel) * 0.14;
    lastY = y;
    if (Math.abs(vel) < 2) vel = 0;
    if (scrolled) {
      scrolled = false;
      onScroll();
    }
    let more = vel !== 0;
    for (const f of each) if (f(t, dt)) more = true;
    if (more) kick();
    else lastT = 0;
  }

  /* ------------------------------------------------------------------ hero */
  const hero = $('.hero');
  const heroState = { vis: true, x: 0, y: 0, tx: 0, ty: 0, last: -1e9, petals: null };

  if (hero) {
    hero.classList.add('has-fx');
    const fx = decor(make('div', 'hero-fx'));
    fx.append(make('i', 'hero-glow'));
    hero.prepend(fx);

    // The title rises word by word, each from behind its own line.
    const h1 = $('h1', hero);
    if (moving && h1 && !h1.children.length) {
      const words = h1.textContent.trim().split(/\s+/);
      h1.textContent = '';
      words.forEach((w, i) => {
        if (i) h1.append(' ');
        const outer = make('span', 'w');
        const inner = make('span', null, w);
        inner.style.setProperty('--i', i);
        outer.append(inner);
        h1.append(outer);
      });
    }
    $$('.hero-text > :not(h1)', hero).forEach((e, i) => e.style.setProperty('--i', i));

    // The kanji: copies of its outline stacked behind it in depth, darker toward the back.
    const glyph = $('.banner > svg', hero);
    if (glyph) {
      const banner = glyph.parentElement;
      const stage = make('div', 'k3d-stage');
      const wrap = make('div', 'k3d-wrap');
      const slab = make('div', 'k3d');
      banner.insertBefore(stage, glyph);
      stage.append(wrap);
      wrap.append(slab);
      slab.append(glyph);
      glyph.classList.add('k3d-face');
      for (const p of glyph.querySelectorAll('path')) p.setAttribute('pathLength', '1');
      const copy = (cls) => {
        const c = decor(glyph.cloneNode(true));
        c.removeAttribute('role');
        c.removeAttribute('aria-label');
        c.setAttribute('focusable', 'false');
        c.setAttribute('class', cls);
        return c;
      };
      const vb = glyph.viewBox && glyph.viewBox.baseVal;
      const ratio = vb && vb.width ? vb.width / vb.height : 1;
      const faceWidth = () => Math.min(glyph.clientWidth, glyph.clientHeight * ratio) || glyph.clientWidth;
      const [front, back] = site === 'kamotsu' ? ['#007E8A', '#00353B'] : ['#A30F18', '#43040A'];
      const n = clamp(Math.round(faceWidth() / 26), 5, 20);
      for (let i = n; i >= 1; i--) {
        const layer = copy('k3d-layer');
        layer.style.setProperty('--f', (i / n).toFixed(4));
        layer.style.fill = mix(front, back, (i - 1) / Math.max(1, n - 1));
        slab.insertBefore(layer, glyph);
      }
      const shadow = copy('k3d-shadow');
      shadow.style.fill = site === 'kamotsu' ? 'rgb(0 44 50 / .55)' : 'rgb(58 0 6 / .55)';
      stage.insertBefore(shadow, wrap);
      slab.append(decor(make('span', 'k3d-reading', site === 'kamotsu' ? 'かもつ' : 'まこと')));
      const size = () => {
        const w = faceWidth();
        const s = stage.style;
        s.setProperty('--d', (w * 0.09).toFixed(1) + 'px');
        s.setProperty('--u', (w / 100).toFixed(3) + 'px');
        s.setProperty('--v', (w / ratio / 100).toFixed(3) + 'px');
        s.setProperty('--fw', w.toFixed(1) + 'px');
        s.setProperty('--fh', (w / ratio).toFixed(1) + 'px');
      };
      size();
      new ResizeObserver(size).observe(glyph);
      parallax.push({ el: banner, k: 0.12, sink: true, wideOnly: true });
      if (site === 'kamotsu') crates(stage);
    }

    if (moving && site === 'makoto') {
      const canvas = decor(make('canvas', 'petals'));
      fx.append(canvas);
      heroState.petals = petals(canvas);
    }

    if (moving) {
      hero.addEventListener('pointermove', (e) => {
        if (e.pointerType === 'touch') return;
        const r = hero.getBoundingClientRect();
        heroState.tx = clamp(((e.clientX - r.left) / r.width) * 2 - 1, -1, 1);
        heroState.ty = clamp(((e.clientY - r.top) / r.height) * 2 - 1, -1, 1);
        heroState.last = performance.now();
        kick();
      }, { passive: true });
      new IntersectionObserver(([e]) => {
        heroState.vis = e.isIntersecting;
        if (heroState.vis) kick();
      }).observe(hero);
      each.push((t, dt) => {
        if (!heroState.vis || document.hidden) return false;
        if (t - heroState.last > 3500) {
          // No pointer, or it has rested: sway slowly on its own.
          heroState.tx = Math.sin(t / 2700) * 0.55;
          heroState.ty = Math.sin(t / 3500 + 1.3) * 0.35;
        }
        const a = 1 - Math.exp(-dt / 260);
        heroState.x += (heroState.tx - heroState.x) * a;
        heroState.y += (heroState.ty - heroState.y) * a;
        hero.style.setProperty('--px', heroState.x.toFixed(4));
        hero.style.setProperty('--py', heroState.y.toFixed(4));
        if (heroState.petals) heroState.petals(dt, t, heroState.x, heroState.y);
        return true;
      });
    }
    hero.classList.add('built');
  }

  /* Cargo crates around 貨, each a CSS cube labelled with a library packaged for Kamotsu. */
  function crates(stage) {
    const have = $$('#libs .lib a').map((a) => a.textContent.trim());
    const labels = ['sha2', 'norito', 'blake2', 'ed25519', 'base64', 'keccak', 'hex'].filter((l) => have.includes(l));
    if (!labels.length) labels.push('貨物');
    // left and top in hundredths of the kanji's width and height, depth in px, size in hundredths
    // of the width, seconds per turn, tilt
    const spots = [
      [-6, 6, 90, 15, 28, 18],
      [92, -4, -140, 17, 36, -14],
      [88, 74, 160, 12, 22, 24],
      [2, 80, -180, 15, 32, -20],
      [44, -16, -300, 11, 44, 12],
      [108, 34, 40, 9, 20, -26],
      [26, 102, 80, 8, 26, 30],
    ];
    spots.forEach(([x, y, z, s, t, ax], i) => {
      const label = labels[i % labels.length];
      const c = decor(make('div', 'crate'));
      c.style.cssText = `--x:${x};--y:${y};--z:${z};--s:${s};--t:${t}s;--ax:${ax}deg;--r:${((i * 0.37) % 1).toFixed(2)};--b:${5 + (i % 3)}s`;
      const cube = make('div', 'cube');
      for (const f of ['fr', 'bk', 'rt', 'lt', 'tp', 'bt']) {
        const face = make('i', 'f ' + f);
        if (f === 'fr' || f === 'bk') face.append(make('b', null, label));
        else if (f === 'rt' || f === 'lt') face.append(make('b', 'kj', '貨'));
        cube.append(face);
      }
      c.append(cube);
      stage.append(c);
    });
  }

  /* Sakura petals on a canvas behind the hero text. Nearer petals are larger, brighter, faster
     and shift further with the pointer. */
  function petals(canvas) {
    const ctx = canvas.getContext('2d');
    if (!ctx) return null;
    const S = 64;
    const sprite = document.createElement('canvas');
    sprite.width = sprite.height = S;
    const g = sprite.getContext('2d');
    g.translate(S / 2, S / 2);
    g.beginPath();
    g.moveTo(0, 27);
    g.bezierCurveTo(21, 13, 23, -15, 7, -28);
    g.lineTo(0, -20);
    g.lineTo(-7, -28);
    g.bezierCurveTo(-23, -15, -21, 13, 0, 27);
    const grad = g.createLinearGradient(0, 27, 0, -28);
    grad.addColorStop(0, '#FFFFFF');
    grad.addColorStop(0.65, '#FFEDEF');
    grad.addColorStop(1, '#FFC4CC');
    g.fillStyle = grad;
    g.fill();

    let W = 0;
    let H = 0;
    let dpr = 1;
    const resize = () => {
      const r = canvas.getBoundingClientRect();
      dpr = Math.min(2, devicePixelRatio || 1);
      W = r.width;
      H = r.height;
      canvas.width = Math.max(1, Math.round(W * dpr));
      canvas.height = Math.max(1, Math.round(H * dpr));
    };
    resize();
    new ResizeObserver(resize).observe(canvas);

    const spawn = (anywhere) => {
      const z = 0.15 + 0.85 * Math.random() ** 1.6;
      const fromLeft = !anywhere && Math.random() < 0.35;
      return {
        x: anywhere ? Math.random() * W : fromLeft ? -30 : Math.random() * W * 1.1 - W * 0.15,
        y: anywhere ? Math.random() * H : fromLeft ? Math.random() * H * 0.7 : -30,
        z,
        s: 7 + 18 * z,
        vx: 0.14 + 0.26 * z,
        vy: 0.2 + 0.46 * z,
        a: Math.random() * 6.28,
        va: (Math.random() - 0.5) * 0.03,
        f: Math.random() * 6.28,
        vf: 0.02 + Math.random() * 0.035,
        w: Math.random() * 6.28,
      };
    };
    const P = Array.from({ length: innerWidth < 700 ? 14 : 34 }, () => spawn(true));

    return (dt, t, px, py) => {
      const k = dt / 16.7;
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
      ctx.clearRect(0, 0, W, H);
      for (let i = 0; i < P.length; i++) {
        let p = P[i];
        p.x += (p.vx + Math.sin(t * 0.0007 + p.w) * 0.35 * p.z) * k;
        p.y += p.vy * k;
        p.a += p.va * k;
        p.f += p.vf * k;
        if (p.y > H + 34 || p.x > W + 40) P[i] = p = spawn(false);
        ctx.setTransform(dpr, 0, 0, dpr, (p.x - px * 44 * p.z) * dpr, (p.y - py * 28 * p.z) * dpr);
        ctx.rotate(p.a);
        ctx.scale(Math.cos(p.f), 0.7 + 0.3 * Math.sin(p.f * 0.7));
        ctx.globalAlpha = 0.22 + 0.62 * p.z;
        ctx.drawImage(sprite, -p.s / 2, -p.s / 2, p.s, p.s);
      }
      ctx.globalAlpha = 1;
    };
  }

  /* ------------------------------------------------------------------ background kanji */
  const marks = site === 'kamotsu'
    ? [['#manifest', '荷', ''], ['#libraries', '庫', 'l'], ['#registry', '道', '']]
    : [['#evidence', '札', ''], ['#proofs', '証', 'l'], ['#roadmap', '道', '']];
  for (const [sel, ch, side] of marks) {
    const sec = $(sel);
    if (!sec) continue;
    sec.classList.add('fx-sec');
    const wm = decor(make('span', side ? 'wm ' + side : 'wm', ch));
    sec.prepend(wm);
    parallax.push({ el: wm, ref: sec, k: 0.2 });
  }

  /* ------------------------------------------------------------------ marquee of names */
  const marquees = [];
  function marquee(before, items) {
    if (!before || !items.length) return;
    const box = decor(make('div', 'marquee'));
    const track = make('div', 'mq-track');
    const set = make('div', 'mq-set');
    for (const [kanji, name] of items) {
      const it = make('span', 'mq-item');
      if (kanji) it.append(make('b', null, kanji));
      it.append(make('em', null, name));
      set.append(it);
    }
    track.append(set);
    box.append(track);
    before.before(box);
    const m = { box, track, set, x: 0, period: 0, vis: false, skew: 0, dir: 1 };
    const fill = () => {
      m.period = set.offsetWidth;
      if (!m.period) return;
      while (track.children.length < 2 || track.scrollWidth < innerWidth + m.period * 1.1) {
        track.append(set.cloneNode(true));
      }
    };
    fill();
    addEventListener('resize', fill);
    if (document.fonts) document.fonts.ready.then(fill);
    marquees.push(m);
  }
  if (site === 'kamotsu') {
    marquee($('#libraries'), $$('#libs .lib a').map((a) => [null, a.textContent.trim()]));
  } else {
    const names = $$('.names .name').map((n) => {
      const kj = $('.kj', n);
      const h3 = $('h3', n);
      const name = h3 ? (h3.firstChild?.textContent || h3.textContent).trim() : '';
      return [kj && !kj.classList.contains('lat') ? kj.textContent.trim() : null, name];
    }).filter(([, name]) => name);
    marquee($('.names')?.closest('section'), names);
  }
  if (moving) {
    for (const m of marquees) {
      new IntersectionObserver(([e]) => {
        m.vis = e.isIntersecting;
        if (m.vis) kick();
      }).observe(m.box);
      each.push((t, dt) => {
        if (!m.vis || !m.period || document.hidden) return false;
        if (Math.abs(vel) > 40) m.dir = vel > 0 ? 1 : -1;
        const speed = m.dir * (42 + Math.min(2000, Math.abs(vel)) * 0.45);
        m.x -= (speed * dt) / 1000;
        m.x = ((m.x % m.period) - m.period) % m.period;
        m.skew += (clamp(-vel / 170, -9, 9) - m.skew) * 0.12;
        m.track.style.transform = `translate3d(${m.x.toFixed(2)}px,0,0) skewX(${m.skew.toFixed(2)}deg)`;
        return true;
      });
    }
  }

  /* ------------------------------------------------------------------ Ofuda, route, dark bands */
  const ofuda = $('.ofuda');
  if (ofuda) {
    const float = make('div', 'ofuda-float');
    ofuda.before(float);
    float.append(ofuda);
    float.dataset.reveal = 'flip';
    float.dataset.tilt = '9';
    const stage = float.parentElement;
    if (stage && stage.classList.contains('ofuda-stage')) parallax.push({ el: stage, k: -0.07 });
  }
  const route = $('.route');
  if (route) {
    const w = make('div', 'route-wrap');
    route.before(w);
    w.append(route);
    const track = decor(make('div', 'route-track'));
    track.append(make('i'));
    w.append(track);
  }
  for (const sec of $$('.dark')) {
    sec.classList.add('fx-sec');
    if (!(moving && fine)) continue;
    const spot = decor(make('i', 'spot'));
    sec.prepend(spot);
    sec.addEventListener('pointermove', (e) => {
      const r = sec.getBoundingClientRect();
      spot.style.translate = `${Math.round(e.clientX - r.left)}px ${Math.round(e.clientY - r.top)}px`;
      spot.classList.add('on');
    }, { passive: true });
    sec.addEventListener('pointerleave', () => spot.classList.remove('on'));
  }
  for (const p of $$('.claims svg path')) p.setAttribute('pathLength', '1');

  if (!moving) return;

  /* ------------------------------------------------------------------ reading progress */
  const nav = $('.nav');
  if (nav) nav.append(decor(make('i', 'nav-progress')));

  function onScroll() {
    const vh = innerHeight;
    const y = scrollY;
    const offs = parallax.map((p) => {
      if (p.sink) return p.wideOnly && !wide.matches ? 0 : Math.min(y, 1600) * p.k;
      const r = (p.ref || p.el.parentElement).getBoundingClientRect();
      if (r.bottom < -vh || r.top > 2 * vh) return null;
      return -(r.top + r.height / 2 - vh / 2) * p.k;
    });
    parallax.forEach((p, i) => {
      if (offs[i] != null) p.el.style.translate = `0 ${offs[i].toFixed(1)}px`;
    });
    if (hero) hero.style.setProperty('--sy', clamp(y / Math.max(1, hero.offsetHeight), 0, 1).toFixed(4));
    if (nav) nav.style.setProperty('--p', clamp(y / Math.max(1, root.scrollHeight - vh), 0, 1).toFixed(4));
  }
  addEventListener('scroll', () => {
    scrolled = true;
    kick();
  }, { passive: true });
  addEventListener('resize', () => {
    scrolled = true;
    kick();
  });

  /* ------------------------------------------------------------------ reveals
     [data-reveal=kind]   the element enters (up, right, rise, flip, wipe)
     [data-stagger=kind]  its children enter one after another
     [data-in]            the element only gains .in; motion.css draws it */
  const plan = [
    ['main h2', 'reveal', 'wipe'],
    ['.head > p', 'reveal', 'up', { d: '.12s' }],
    ['main .lede', 'reveal', 'up', { d: '.1s' }],
    ['.note, .limits, .filters, main .command', 'reveal', 'up'],
    ['.pair > .editor, .shell', 'reveal', 'rise'],
    ['.pair > .term, .cmd-grid .term', 'reveal', 'rise', { d: '.12s' }],
    ['.claims, .points', 'stagger', 'right', { gap: 110 }],
    ['.req', 'stagger', 'right', { gap: 80 }],
    ['.legend', 'stagger', 'up', { gap: 60 }],
    ['.findings', 'stagger', 'up', { gap: 110 }],
    ['.keys, .foot-grid', 'stagger', 'up', { gap: 80 }],
    ['.names', 'stagger', 'up', { gap: 40, cap: 14 }],
    ['.after, .kamotsu-grid, .makoto-grid', 'stagger', 'up', { gap: 120 }],
    ['.cmds', 'stagger', 'up', { gap: 50, cap: 12, pairs: true }],
    ['.libs', 'stagger', 'up', { gap: 30, cap: 18 }],
    ['.use', 'stagger', 'rise', { gap: 120 }],
    ['.chart, .route, .road, .tags, main .saw', 'in', ''],
  ];
  const marked = (e) => e.matches('[data-reveal],[data-stagger],[data-in]');
  for (const [sel, kind, value, opt = {}] of plan) {
    for (const e of $$(sel)) {
      if (marked(e) || e.closest('.hero')) continue;
      e.dataset[kind] = value;
      if (opt.d) e.style.setProperty('--d', opt.d);
      if (opt.gap) e.style.setProperty('--gap', opt.gap + 'ms');
      if (opt.cap) e.style.setProperty('--cap', opt.cap);
      if (kind !== 'reveal') {
        [...e.children].forEach((c, i) => c.style.setProperty('--i', opt.pairs ? i >> 1 : i));
      }
      if (value === 'rise' || value === 'flip') {
        const host = kind === 'stagger' ? e : e.parentElement;
        if (host) host.style.perspective = '1600px';
      }
    }
  }
  const ofudaFloat = $('.ofuda-float');
  if (ofudaFloat && ofudaFloat.parentElement) ofudaFloat.parentElement.style.perspective = '1200px';

  const settle = (e) => {
    const n = e.matches('[data-stagger],[data-in]') ? Math.min(e.children.length, 18) : 1;
    setTimeout(() => e.classList.add('done'), 1900 + n * 120);
  };
  // A wipe starts clipped to nothing and Chrome intersects the clipped box, so on
  // narrow screens it would never enter: watch its parent for it instead.
  const watched = new Map();
  const revealIO = new IntersectionObserver((entries) => {
    for (const en of entries) {
      if (!en.isIntersecting) continue;
      revealIO.unobserve(en.target);
      for (const e of watched.get(en.target)) {
        e.classList.add('in');
        settle(e);
      }
    }
  }, { rootMargin: '0px 0px -10% 0px' });
  for (const e of $$('[data-reveal],[data-stagger],[data-in]')) {
    const t = (e.dataset.reveal === 'wipe' && e.parentElement) || e;
    if (!watched.has(t)) {
      watched.set(t, []);
      revealIO.observe(t);
    }
    watched.get(t).push(e);
  }

  /* ------------------------------------------------------------------ counters */
  const NUM = /\d+(?:\.\d+)?/g;
  const places = (m) => (m.split('.')[1] || '').length;
  const counters = $$('.findings b, .chart .num.p b, .ofuda .big').map((el) => {
    const texts = [];
    const tw = document.createTreeWalker(el, NodeFilter.SHOW_TEXT);
    for (let t; (t = tw.nextNode());) {
      if (t.parentElement.closest('small') || !/\d/.test(t.data)) continue;
      texts.push({ t, tpl: t.data });
      t.data = t.data.replace(NUM, (m) => (0).toFixed(places(m)));
    }
    return { el, texts };
  }).filter((c) => c.texts.length);
  const count = (c) => {
    const t0 = performance.now();
    const dur = 1700;
    const step = (now) => {
      const p = clamp((now - t0) / dur, 0, 1);
      const e = 1 - (1 - p) ** 4;
      for (const { t, tpl } of c.texts) {
        t.data = tpl.replace(NUM, (m) => (parseFloat(m) * e).toFixed(places(m)));
      }
      if (p < 1) requestAnimationFrame(step);
    };
    requestAnimationFrame(step);
  };
  const countIO = new IntersectionObserver((entries) => {
    for (const en of entries) {
      if (!en.isIntersecting) continue;
      countIO.unobserve(en.target);
      const c = counters.find((x) => x.el === en.target);
      if (c) setTimeout(() => count(c), 250);
    }
  }, { threshold: 0.6 });
  for (const c of counters) countIO.observe(c.el);

  /* ------------------------------------------------------------------ typed terminals
     The command types itself out; each line of output follows, and a fresh prompt waits. */
  function splitLines(pre) {
    const lines = [[]];
    (function walk(node, chain) {
      for (const c of [...node.childNodes]) {
        if (c.nodeType === 3) {
          c.data.split('\n').forEach((part, i) => {
            if (i) lines.push([]);
            if (part) lines[lines.length - 1].push([chain, part]);
          });
        } else if (c.nodeType === 1) {
          walk(c, [...chain, c]);
        }
      }
    })(pre, []);
    pre.textContent = '';
    return lines.map((segs, i) => {
      if (i) pre.append('\n');
      const ln = make('span', 'ln');
      for (const [chain, text] of segs) {
        let host = ln;
        for (const e of chain) {
          const c = e.cloneNode(false);
          host.append(c);
          host = c;
        }
        host.append(text);
      }
      pre.append(ln);
      return ln;
    });
  }
  const terminals = $$('.term pre').map((pre) => {
    const lines = splitLines(pre);
    const end = make('span', 'ln end');
    end.append(make('span', 'p', '$'), ' ');
    pre.append('\n', end);
    const caret = decor(make('i', 'caret'));
    let first = lines.findIndex((l) => l.querySelector('.cmp'));
    if (first < 1) first = 1;
    const typed = [];
    lines.slice(0, first).forEach((ln, i) => {
      const tw = document.createTreeWalker(ln, NodeFilter.SHOW_TEXT);
      for (let t; (t = tw.nextNode());) {
        if (t.parentElement.closest('.p')) continue;
        typed.push({ ln, t, full: t.data });
        t.data = '';
      }
      if (i === 0) {
        ln.classList.add('on');
        ln.append(caret);
      }
    });
    pre.classList.add('typing');
    return { pre, lines, first, typed, end, caret };
  });
  async function play(term) {
    const { lines, first, typed, end, caret } = term;
    await wait(600);
    for (const { ln, t, full } of typed) {
      ln.classList.add('on');
      t.after(caret);
      for (let i = 1; i <= full.length; i++) {
        t.data = full.slice(0, i);
        await wait(16 + Math.random() * 40);
      }
    }
    await wait(420);
    for (const ln of lines.slice(first)) {
      await wait((ln.querySelector('.ok') ? 240 : ln.querySelector('.cmp') ? 110 : 60) + Math.random() * 60);
      ln.classList.add('on');
      ln.append(caret);
    }
    await wait(300);
    end.classList.add('on');
    end.append(caret);
  }
  const typeIO = new IntersectionObserver((entries) => {
    for (const en of entries) {
      if (!en.isIntersecting) continue;
      typeIO.unobserve(en.target);
      const term = terminals.find((x) => x.pre === en.target);
      if (term) play(term);
    }
  }, { threshold: 0.4 });
  for (const t of terminals) typeIO.observe(t.pre);

  /* ------------------------------------------------------------------ hover: tilt, magnets */
  for (const img of $$('.kamotsu-grid > img, .makoto-grid > img')) {
    img.classList.add('bob');
    img.dataset.tilt = '14';
  }
  for (const b of $$('.hero .btn, .kamotsu .btn, .makoto .btn')) b.dataset.magnet = '';
  if (fine) {
    for (const el of $$('[data-tilt]')) {
      const max = parseFloat(el.dataset.tilt) || 8;
      let r = null;
      let ev = null;
      let queued = 0;
      el.addEventListener('pointerenter', () => {
        r = el.getBoundingClientRect();
        el.classList.add('tilting');
      });
      el.addEventListener('pointermove', (e) => {
        ev = e;
        if (queued) return;
        queued = requestAnimationFrame(() => {
          queued = 0;
          if (!r) r = el.getBoundingClientRect();
          const nx = clamp((ev.clientX - r.left) / r.width, 0, 1);
          const ny = clamp((ev.clientY - r.top) / r.height, 0, 1);
          el.style.setProperty('--tx', ((nx - 0.5) * 2 * max).toFixed(2) + 'deg');
          el.style.setProperty('--ty', ((0.5 - ny) * 2 * max).toFixed(2) + 'deg');
          el.style.setProperty('--mx', (nx * 100).toFixed(1) + '%');
          el.style.setProperty('--my', (ny * 100).toFixed(1) + '%');
        });
      });
      el.addEventListener('pointerleave', () => {
        r = null;
        el.classList.remove('tilting');
        el.style.setProperty('--tx', '0deg');
        el.style.setProperty('--ty', '0deg');
      });
    }
    for (const b of $$('[data-magnet]')) {
      b.addEventListener('pointermove', (e) => {
        const r = b.getBoundingClientRect();
        const dx = e.clientX - (r.left + r.width / 2);
        const dy = e.clientY - (r.top + r.height / 2);
        b.style.translate = `${(dx * 0.22).toFixed(1)}px ${(dy * 0.32).toFixed(1)}px`;
      });
      b.addEventListener('pointerleave', () => {
        b.style.translate = '';
      });
    }
    // A cargo tag swings when the pointer brushes it, on top of its idle sway.
    for (const tag of $$('.nifuda')) {
      tag.addEventListener('pointerenter', () => {
        tag.animate(
          [{ rotate: '0deg' }, { rotate: '2.8deg' }, { rotate: '-1.9deg' }, { rotate: '1deg' }, { rotate: '-.4deg' }, { rotate: '0deg' }],
          { duration: 1700, easing: 'ease-out', composite: 'add' },
        );
      });
    }
  }

  /* ------------------------------------------------------------------ library filter
     Libraries that appear after a search pop in; a category chip re-deals the whole list. */
  const libs = $('#libs');
  if (libs) {
    let chip = false;
    document.addEventListener('click', (e) => {
      if (e.target.closest && e.target.closest('.chip')) {
        chip = true;
        setTimeout(() => { chip = false; });
      }
    }, true);
    new MutationObserver((records) => {
      const items = chip
        ? $$('.lib:not([hidden])', libs)
        : [...new Set(records.map((r) => r.target))].filter((li) => li.matches('.lib') && !li.hidden);
      chip = false;
      for (const li of items) li.classList.remove('pop');
      void libs.offsetWidth;
      items.forEach((li, j) => {
        li.style.setProperty('--j', j);
        li.classList.add('pop');
      });
    }).observe(libs, { subtree: true, attributes: true, attributeFilter: ['hidden'] });
  }

  root.classList.add('ready');
  kick();
})();
