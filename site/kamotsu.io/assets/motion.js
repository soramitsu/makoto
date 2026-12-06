/* Motion for makoto-lang.org and kamotsu.io.

   Both sites carry identical copies of this file and of motion.css. Edit one, then copy it to the
   other site's assets/ directory.

   The pages are complete without it. A line in each home page's <head> marks <html> with .motion,
   or with .still when the reader has asked the system for reduced motion, and names the site in
   data-site. This script then:
   - builds the hero: the kanji becomes an extruded slab that turns toward the pointer and tips
     back as the page scrolls, the dandara hem rises into place, and sakura petals drift
     (makoto-lang.org) or cargo crates float around the kanji (kamotsu.io);
   - checks the hero's proof card: the contract, the code and its obligations arrive in turn and
     the seal lands as the slab settles (makoto-lang.org);
   - reveals sections as they enter the viewport, counts the figures up, types the terminal
     transcripts, seals the closing invitation when its transcript finishes, and draws the
     charts, the route and the roadmaps;
   - draws a table marked data-chart="pairs" as paired bars, and plays the parallel-loop
     schematic (figure.par) for each scenario in its JSON;
   - adds scroll parallax to large background kanji, a marquee of names that runs with the
     scroll, tilt and a foil glare on the Ofuda, magnetic buttons and a reading-progress line.
   Under .still it builds only the static parts (the slab at rest, the crates, the marquee and
   the background kanji) and starts nothing that moves. The hidden "before" states
   apply only under html.ready, which this script sets once it is observing the page, so nothing
   stays hidden if the script fails; motion.css also shows the hero after 2.5 s on its own.

   - plays the explainers beside the steps of a toolchain run, under .still too: there they show
     the end of the run, and a chosen step, without moving. Each reserves the height of its
     tallest state, so playing it never moves the page.
   The explainers' words and data are in the pages, including the names of their button groups
   (data-ctl-label, or the heading above). A .hero-side around the banner and the proof card
   sinks as one with the scroll. Everything else is found by the pages' existing class names,
   so the HTML carries no motion markup. */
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
      // A .hero-side holding the banner and the proof card sinks as one, so they never meet
      parallax.push({ el: banner.closest('.hero-side') || banner, k: 0.12, sink: true, wideOnly: true });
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

    // The proof card: CSS plays .pc-play; the count of obligations runs up as its tiles arrive.
    const card = $('.proof-card', hero);
    if (card && moving) {
      const nEl = $('.pc-n', card);
      const total = nEl ? parseInt(nEl.textContent, 10) || 0 : 0;
      let timer = 0;
      const playCard = () => {
        clearTimeout(timer);
        card.classList.remove('pc-play');
        void card.offsetWidth;
        card.classList.add('pc-play');
        if (!nEl) return;
        nEl.textContent = '0';
        timer = setTimeout(() => {
          const t0 = performance.now();
          const step = (now) => {
            const p = clamp((now - t0) / 560, 0, 1);
            nEl.textContent = String(Math.round(p * total));
            if (p < 1) requestAnimationFrame(step);
          };
          requestAnimationFrame(step);
        }, 1050);
      };
      playCard();
      const again = $('.pc-replay', card);
      if (again) {
        again.hidden = false;
        again.addEventListener('click', playCard);
      }
    }
  }

  /* Cargo crates around 貨, each a CSS cube labelled with a library packaged for Kamotsu. Nothing
     passes in front of the character: a crate that overlaps it stands at least 240px behind the
     slab's plane, deeper than any part of the slab reaches when it turns or tips, and a crate in
     front keeps clear of it, to its right or on the ground below it (kamotsu.io reserves that
     band under the kanji on wide pages). */
  function crates(stage) {
    const have = $$('#libs .lib a').map((a) => a.textContent.trim());
    const labels = ['sha2', 'norito', 'blake2', 'ed25519', 'base64', 'keccak', 'hex'].filter((l) => have.includes(l));
    if (!labels.length) labels.push('貨物');
    // left and top in hundredths of the kanji's width and height, depth in px, size in hundredths
    // of the width, seconds per turn, tilt
    const spots = [
      [-8, 4, -240, 15, 28, 18],
      [86, -8, -260, 16, 36, -14],
      [110, 44, 120, 12, 22, 24],
      [-2, 72, -280, 15, 32, -20],
      [44, -14, -340, 11, 44, 12],
      [112, 6, 50, 9, 20, -26],
      [110, 104, 40, 9, 26, 30],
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
    $$('dl > *', ofuda).forEach((e, i) => e.style.setProperty('--i', i));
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

  /* ------------------------------------------------------------------ explainers
     One .xp block on each home page walks through a run of the toolchain: kamotsu check on the
     binary search (makoto-lang.org) and kamotsu verify on the transfer release (kamotsu.io). The
     page holds the words, which read on their own: the numbered steps, one .xp-out per scenario
     (data-scn, with its button label in data-label) and the run's identifiers and messages in a
     JSON script. This builds the drawing (.xp-stage) and a button per scenario, and plays the
     run when the drawing comes into view. A drawing's state is the classes s0, s1, … on its
     stage, so CSS transitions do the moving; to jump to a step, the stage takes those classes
     with transitions off (.xp-snap). Under .still nothing plays: the drawing shows the end of
     the run, and choosing a step shows the state after it. */
  // Name a button group from the page: its own label if the markup gives one, otherwise the
  // heading it sits under (given an id if it has none).
  let named = 0;
  const nameGroup = (group, label, heading) => {
    if (label) group.setAttribute('aria-label', label);
    else if (heading) {
      if (!heading.id) heading.id = `fx-group-${++named}`;
      group.setAttribute('aria-labelledby', heading.id);
    }
  };
  const tweens = new WeakMap();
  // fn(t) for t from 0 to 1 over ms, starting after delay; a later call for el cancels it
  const tween = (el, ms, fn, delay = 0) => {
    const id = (tweens.get(el) || 0) + 1;
    tweens.set(el, id);
    if (ms <= 0 && delay <= 0) {
      fn(1);
      return;
    }
    const t0 = performance.now() + delay;
    const f = (now) => {
      if (tweens.get(el) !== id) return;
      if (now >= t0) {
        const t = ms > 0 ? clamp((now - t0) / ms, 0, 1) : 1;
        fn(t);
        if (t >= 1) return;
      }
      requestAnimationFrame(f);
    };
    requestAnimationFrame(f);
  };
  const html = (s) => {
    const t = document.createElement('template');
    t.innerHTML = s;
    return t.content;
  };
  // Tool output, one line per string; refusals and errors in red, acceptance in green
  const outLines = (el, text) => {
    el.replaceChildren(...String(text).split('\n').map((line, k) => {
      const d = make('div');
      d.style.setProperty('--k', k);
      const m = /^(error\[\w+\]:)(.*)$/.exec(line);
      if (m) d.append(make('span', 'er', m[1]), m[2]);
      else if (/^(refused|Kamotsu refused)/.test(line)) d.append(make('span', 'er', line));
      else if (/^(accepted|check passed)/.test(line)) d.append(make('span', 'ok', line));
      else d.textContent = line;
      return d;
    }));
  };
  const XP = {};

  // makoto-lang.org: kamotsu check, as written and with lo = mid
  const SAFETY = ['overflow', 'bounds', 'div_zero', 'shift', 'termination'];
  const GROUPS = ['Safety', 'Contracts', 'Well-formedness', 'Examples'];
  const groupOf = (cls) => (SAFETY.includes(cls) ? 0 : cls === 'spec_wf' ? 2 : cls === 'example' ? 3 : 1);
  XP.check = (stage, data) => {
    stage.classList.add('xc');
    stage.append(html(
      '<div class="xc-src"><div class="xc-bar"><span class="xc-file"></span><span class="xc-files"></span></div>' +
      '<pre class="xc-code"></pre><div class="xc-fe"><span>Makotoc</span><i style="--k:0">types</i><i style="--k:1">modes</i>' +
      '<span>Shimenawa</span><i style="--k:2">ownership</i><i style="--k:3">loans</i><i style="--k:4">effects</i><i style="--k:5">capabilities</i></div></div>' +
      '<div class="xc-core"><span class="xc-lbl">Core</span><span><span class="xc-dg"></span><span class="xc-ell">…</span></span><span class="xc-chg">a different program</span></div>' +
      '<div class="xc-obl"><div class="xc-meter"><span><b class="xc-n">0</b>obligations</span><span><b class="xc-r">0</b>replayed</span></div>' +
      '<div class="xc-groups"></div><div class="xc-foot"><span class="xc-read"></span><span class="xc-key">' +
      '<span><i class="tk"></i></span><span><i class="tk ev"></i></span><span><i class="tk ok"></i></span></span></div>' +
      '<div class="xc-seal">誠</div><div class="xc-no"><b>誠</b><small>not sealed</small></div></div><div class="xc-res"><div></div></div>'));
    // The loop of the binary search, without its comment, from the source the page shows above
    const impl = $('#file-impl');
    const src = impl ? impl.innerHTML.split('\n') : [];
    const plain = (l) => l.replace(/<[^>]+>/g, '');
    const a = src.findIndex((l) => /^\s*while\b/.test(plain(l)));
    const b = a < 0 ? -1 : src.findIndex((l, j) => j > a && plain(l) === '    }');
    if (b > a) {
      $('.xc-code', stage).innerHTML = src.slice(a, b + 1).filter((l) => !/^\s*\/\//.test(plain(l))).map((l, k) => {
        const t = plain(l);
        const cls = /^\s*(while|decreases)\b/.test(t) ? ' xc-loop' : /lo = mid \+/.test(t) ? ' xc-edit' : '';
        const line = l.replace(/^ {4}/, '').replace(/(lo = mid)( \+ <span class="n">1<\/span>)/, '$1<span class="xc-plus">$2</span>');
        return `<span class="xl${cls}" style="--k:${k}">${line || ' '}</span>`;
      }).join('');
    }
    // The legend's three words come from the page: obligation generated, evidence found, replayed
    const legend = Array.isArray(data.legend) && data.legend.length === 3 ? data.legend : ['derived', 'evidence found', 'replayed'];
    $$('.xc-key > span', stage).forEach((k, j) => k.append(legend[j]));
    $('.xc-file', stage).textContent = data.file;
    $('.xc-files', stage).textContent = `${data.sources} source files`;
    const groups = $('.xc-groups', stage);
    const nEl = $('.xc-n', stage);
    const rEl = $('.xc-r', stage);
    const read = $('.xc-read', stage);
    const dg = $('.xc-dg', stage);
    const res = $('.xc-res > div', stage);
    let scn = '';
    let list = [];
    let said = ['', false];
    const say = (text, bad = false) => {
      said = [text, bad];
      read.textContent = text;
      read.classList.toggle('bad', bad);
    };
    groups.addEventListener('pointerover', (e) => {
      const t = e.target.closest('.ob');
      const o = t && list[+t.dataset.k];
      if (!o || !stage.classList.contains('s3')) return;
      const s5 = stage.classList.contains('s5');
      const s4 = stage.classList.contains('s4');
      const state = o.open ? (s5 ? 'open' : s4 ? 'no evidence' : 'derived') : s5 ? 'replayed' : s4 ? 'evidence found' : 'derived';
      read.textContent = `${o.id}  ${o.cls}, ${state}`;
      read.classList.toggle('bad', o.open && s4);
    });
    groups.addEventListener('pointerleave', () => say(...said));
    return {
      n: 7,
      reset(s) {
        scn = s;
        const d = data[s];
        stage.dataset.scn = s;
        for (let i = 0; i < 7; i++) stage.classList.remove('s' + i);
        list = d.obligations.map(([id, cls, st], k) => ({ id, cls, k, open: st === 'open', g: groupOf(cls) }));
        groups.replaceChildren(...GROUPS.map((name, g) => {
          const mine = list.filter((o) => o.g === g);
          const row = make('div', `xc-g xc-g${g}`);
          const label = make('span', '', name);
          label.append(make('b', '', String(mine.length)));
          const tiles = make('span', 'xc-ts');
          for (const o of mine) {
            const t = make('i', o.open ? 'ob open' : 'ob ev');
            t.dataset.k = o.k;
            t.style.setProperty('--k', o.k);
            tiles.append(t);
          }
          row.append(label, tiles);
          return row;
        }));
        dg.textContent = d.core;
        dg.style.setProperty('--w', d.core.length);
        outLines(res, d.result);
        tween(nEl, 0, () => { nEl.textContent = '0'; });
        tween(rEl, 0, () => { rEl.textContent = '0'; });
        tween(read, 0, () => say(''));
      },
      at(i, snap) {
        stage.classList.add('s' + i);
        const d = data[scn];
        const n = list.length;
        const open = list.filter((o) => o.open);
        const ms = (v) => (snap ? 0 : v);
        if (i === 3) {
          const counts = GROUPS.map((g, j) => `${list.filter((o) => o.g === j).length} ${g.toLowerCase()}`);
          tween(nEl, ms(n * 26 + 250), (t) => { nEl.textContent = Math.round(t * n); });
          tween(read, ms(n * 26 + 250), (t) => {
            if (t < 1) {
              const o = list[Math.min(n - 1, Math.floor(t * n))];
              read.textContent = `${o.id}  ${o.cls}`;
              read.classList.remove('bad');
            } else say(`Ukehi derived ${n} obligations: ${counts.join(', ')}`);
          });
          return { ms: n * 26 + 1500 };
        }
        if (i === 4) {
          tween(read, 0, () => {
            say(open.length ? `no evidence for ${open[0].id}: ${d.open}` : `evidence found for all ${n} obligations`, open.length > 0);
          }, ms(n * 20 + 300));
          return { ms: n * 20 + 1500 };
        }
        if (i === 5) {
          const ok = n - open.length;
          tween(rEl, ms(n * 24 + 250), (t) => { rEl.textContent = Math.round(t * ok); });
          tween(read, 0, () => {
            say(`Saniwa accepted ${ok} of ${n}` + (open.length ? `; ${open.length} obligation is open` : ''), open.length > 0);
          }, ms(n * 24 + 250));
          return { ms: n * 24 + 1500 };
        }
        if (i === 6) return { ms: 900, fail: open.length > 0 };
        return { ms: [scn === 'bug' ? 2300 : 1300, 2000, 1700][i] };
      },
      end() {
        // The page's outcome sentence, or for a refusal what is still open; the seal hangs over
        // the obligations unstamped.
        const open = list.filter((o) => o.open);
        if (data[scn].outcome) say(data[scn].outcome, open.length > 0);
        else if (open.length) say(`open obligation ${open[0].id}: ${data[scn].claim || data[scn].open}`, true);
      },
    };
  };

  // kamotsu.io: kamotsu verify on an honest, an edited and a tampered release
  const READS = [['of'], ['src'], ['src'], ['of'], ['ev', 'of'], ['src'], ['src', 'exe'], []];
  const STEP_MS = [1500, 1500, 2300, 2000, 2300, 1500, 2300, 1500];
  const MSG_AT = ['.9s', '.8s', '1.7s', '1.2s', '1.9s', '.8s', '1.4s', '.5s'];
  const BYTES = 40;
  XP.verify = (stage, data, box) => {
    stage.classList.add('kv');
    const names = $$('.xp-steps > li > b', box).map((b) => b.textContent.replace(/[.:]\s*$/, ''));
    const inputs = make('div', 'kv-in');
    const cards = {};
    for (const [key, name, what] of data.inputs) {
      const c = make('div', 'kv-c');
      c.append(make('b', '', name.replace(/\./g, '.\u200b')), make('span', '', what), make('em', 'kv-mark'));
      cards[key] = c;
      inputs.append(c);
    }
    const rail = make('div', 'kv-rail');
    const line = make('i', 'kv-line');
    line.append(make('i'));
    const nodeRow = make('div', 'kv-nodes');
    const nodes = names.map((name, i) => {
      const n = make('span', 'kv-node', String(i + 1));
      n.append(make('small', '', name.toLowerCase()));
      nodeRow.append(n);
      return n;
    });
    rail.append(line, make('i', 'kv-tok'), nodeRow);
    const panels = make('div', 'kv-panels');
    const P = names.map((name, i) => {
      const p = make('div', 'kv-p');
      p.style.setProperty('--md', MSG_AT[i]);
      p.append(make('div', 'kv-h', `Step ${i + 1} · ${name}`), make('div', 'kv-body'), make('div', 'kv-msg'));
      panels.append(p);
      return p;
    });
    const body = (i) => P[i].children[1];
    const tiles = (cls) => {
      const ts = make('div', cls);
      data.goals.forEach((id, k) => {
        const t = make('i', 'ob');
        t.style.setProperty('--k', k);
        t.title = id;
        ts.append(t);
      });
      return ts;
    };
    // 1: the Ofuda's fields
    const keys = make('div', 'kv-keys');
    data.ofuda.forEach((k, j) => {
      const e = make('i', '', k);
      e.style.setProperty('--k', j);
      keys.append(e);
    });
    body(0).append(keys);
    // 2: the sources, by the verifier's own rules
    const files = make('div', 'kv-files');
    const fileRows = data.sources.map(([path, role], k) => {
      const f = make('div', 'kv-f');
      f.style.setProperty('--k', k);
      f.append(make('span', '', path), make('em', '', role));
      files.append(f);
      return f;
    });
    body(1).append(files);
    // 3: Core and the goals, regenerated
    const core = make('div', 'kv-core');
    const dg = make('span', 'kv-dg', data.core);
    dg.style.setProperty('--w', data.core.length);
    core.append('Core ', dg, '…');
    body(2).append(core, tiles('kv-ts'));
    // 4: each field against the Ofuda's; 5: replay; 6, 8: policy
    const cmp = make('div', 'kv-cmp');
    body(3).append(cmp);
    const cnt = make('b', 'kv-cnt', '0');
    const meta = make('div', 'kv-meta');
    meta.append(cnt, `of ${data.goals.length} accepted`);
    body(4).append(meta, tiles('kv-ts rp'));
    const checks = (rows) => {
      const d = make('div', 'kv-pol');
      const marks = rows.map((text, k) => {
        const r = make('div');
        r.style.setProperty('--k', k);
        const m = make('b', '', '✓');
        r.append(m, make('span', '', text));
        d.append(r);
        return m;
      });
      return [d, marks];
    };
    const [pol] = checks(data.policies);
    body(5).append(pol);
    // 7: the rebuilt bytes against the presented artifact's
    const bytes = make('div', 'kv-bytes');
    const cells = [];
    for (const label of ['rebuilt', 'presented']) {
      const strip = make('div', 'kv-strip');
      for (let k = 0; k < BYTES; k++) {
        const c = make('i', 'kv-b');
        c.style.setProperty('--k', k);
        strip.append(c);
        cells.push(c);
      }
      bytes.append(make('span', '', label), strip);
    }
    body(6).append(bytes);
    const [last, [lastMark]] = checks([data.remaining]);
    body(7).append(last);
    const stamp = make('div', 'kv-stamp');
    stamp.append(make('b'), make('span'));
    inputs.append(stamp);
    stage.append(inputs, rail, panels);
    let scn = '';
    return {
      n: 8,
      reset(s) {
        scn = s;
        stage.dataset.scn = s;
        for (let i = 0; i < 8; i++) stage.classList.remove('s' + i);
        stage.style.setProperty('--q', 0);
        for (const p of P) p.classList.remove('cur');
        for (const n of nodes) {
          tween(n, 0, () => {});
          n.className = 'kv-node';
        }
        for (const [key, c] of Object.entries(cards)) {
          c.classList.remove('on');
          const m = data.marks[s];
          c.lastChild.textContent = m && m[0] === key ? m[1] : '';
        }
        fileRows.forEach((f, k) => f.classList.toggle('ed', s === 'edit' && data.sources[k][0] === data.edited));
        let k = 0;
        cmp.replaceChildren(...data.fields.flatMap(([field, differ = 0, detail = '']) => {
          const bad = s === 'edit' && differ > 0;
          const row = [make('span', 'kv-fd', field), make('span', bad ? 'kv-s ne' : 'kv-s', bad ? '≠' : '='), make('span', 'kv-d', bad ? detail : '')];
          for (const e of row) e.style.setProperty('--k', k);
          k++;
          return row;
        }));
        const x = Math.round(BYTES * 0.65);
        cells.forEach((c, j) => {
          const at = j % BYTES;
          c.classList.toggle('kv-x', s === 'flip' && at === x);
          c.classList.toggle('kv-past', s === 'flip' && at > x);
        });
        lastMark.textContent = s === 'flip' ? '✕' : '✓';
        lastMark.classList.toggle('ne', s === 'flip');
        P.forEach((p, i) => {
          const m = data.msg[i];
          outLines(p.lastChild, typeof m === 'string' ? m : m[s] ?? m.ok);
        });
        tween(cnt, 0, () => { cnt.textContent = '0'; });
        const ok = s === 'ok';
        stamp.classList.toggle('no', !ok);
        stamp.firstChild.textContent = ok ? '受理' : '却下';
        stamp.lastChild.textContent = ok ? 'accepted' : 'refused';
      },
      at(i, snap) {
        const fail = (scn === 'edit' && i === 3) || (scn === 'flip' && i >= 6);
        const ms = STEP_MS[i] + (fail ? 900 : 0);
        stage.classList.add('s' + i);
        stage.style.setProperty('--q', i / 7);
        P.forEach((p, j) => p.classList.toggle('cur', j === i));
        nodes.forEach((n, j) => n.classList.toggle('at', j === i));
        for (const [key, c] of Object.entries(cards)) c.classList.toggle('on', READS[i].includes(key));
        tween(nodes[i], 0, () => nodes[i].classList.add(fail ? 'fail' : 'pass'), snap ? 0 : ms - 700);
        if (i === 4) tween(cnt, snap ? 0 : data.goals.length * 55 + 200, (t) => { cnt.textContent = Math.round(t * data.goals.length); }, snap ? 0 : 150);
        return { ms, fail, stop: scn === 'edit' && i === 3 };
      },
      end() {
        for (const n of nodes) n.classList.remove('at');
        for (const c of Object.values(cards)) c.classList.remove('on');
      },
    };
  };

  for (const box of $$('.xp[data-xp]')) {
    const side = $('.xp-side', box);
    const list = $('.xp-steps', box);
    const steps = list ? $$(':scope > li', list) : [];
    const outs = $$('.xp-out[data-scn]', box);
    let data = null;
    try {
      data = JSON.parse($('.xp-data', box).textContent);
    } catch (err) {
      data = null;
    }
    if (!XP[box.dataset.xp] || !side || !data || !steps.length || !outs.length) continue;
    const stage = decor(make('div', 'xp-stage'));
    const run = XP[box.dataset.xp](stage, data, box);
    const cap = make('div', 'xp-cap');
    stage.append(cap);
    // data-ctl-label on the .xp names the button group (otherwise the side's heading does); each
    // .xp-out's data-label (`code` in backticks) is its button's words and data-label-aria its
    // accessible name.
    const ctl = make('div', 'xp-ctl');
    ctl.setAttribute('role', 'group');
    nameGroup(ctl, box.dataset.ctlLabel, $('h2, h3', side));
    let scn = outs[0].dataset.scn;
    const buttons = outs.map((o) => {
      const b = make('button', 'xp-scn');
      String(o.dataset.label || o.dataset.scn).split('`').forEach((part, j) => {
        if (part) b.append(j % 2 ? make('code', '', part) : part);
      });
      if (o.dataset.labelAria) b.setAttribute('aria-label', o.dataset.labelAria);
      b.type = 'button';
      b.dataset.scn = o.dataset.scn;
      ctl.append(b);
      return b;
    });
    const again = make('button', 'xp-replay', box.dataset.replayLabel || 'Replay');
    again.type = 'button';
    if (moving) ctl.append(again);
    list.before(ctl);
    side.after(stage);
    outs[0].parentElement.setAttribute('aria-live', 'polite');
    box.classList.add('xp-on');

    // Reserve the height of the tallest state, measured by taking every step of every scenario
    // at once (and every caption), so that playing the run never moves the page. Measured while
    // idle: at first, once the fonts arrive, and again before or after a run if the width has
    // changed. Afterwards the stage is put back in the state it showed.
    let running = false;
    let measuredAt = -1;
    let lastUpto = null;
    const caps = [...steps.map((li, j) => `<span class="xp-cap-n">${j + 1}</span>` + li.innerHTML), ...outs.map((o) => o.innerHTML)];
    const outsBox = outs[0].parentElement;
    const reserve = (restore = true) => {
      const w = stage.clientWidth;
      if (running || !w || w === measuredAt) return;
      measuredAt = w;
      const keep = cap.innerHTML;
      stage.style.minHeight = '';
      cap.style.minHeight = '';
      stage.classList.add('xp-snap');
      let capH = 0;
      for (const html of caps) {
        cap.innerHTML = html;
        capH = Math.max(capH, cap.offsetHeight);
      }
      cap.innerHTML = keep;
      if (capH) cap.style.minHeight = `${capH}px`;
      // The outcome shown for each scenario; on narrow screens it sits below the stage
      outsBox.style.minHeight = '';
      let outH = 0;
      for (const o of outs) {
        for (const p of outs) p.classList.toggle('on', p === o);
        outH = Math.max(outH, outsBox.offsetHeight);
      }
      for (const o of outs) o.classList.toggle('on', o.dataset.scn === scn);
      if (outH) outsBox.style.minHeight = `${outH}px`;
      let h = stage.offsetHeight;
      for (const o of outs) {
        run.reset(o.dataset.scn);
        for (let i = 0; i < run.n; i++) {
          const r = run.at(i, true);
          h = Math.max(h, stage.offsetHeight);
          if (r.stop) break;
        }
        if (run.end) run.end();
        stage.classList.add('end');
        h = Math.max(h, stage.offsetHeight);
        stage.classList.remove('end');
      }
      stage.style.minHeight = `${h}px`;
      stage.classList.remove('xp-snap');
      if (!restore) return;
      if (lastUpto === null) run.reset(scn);
      else play(Infinity, lastUpto);
    };
    new ResizeObserver(() => reserve()).observe(stage);

    const status = [];
    const paint = (cur) => {
      steps.forEach((li, j) => {
        li.classList.toggle('xp-now', j === cur);
        for (const k of ['done', 'fail', 'skip']) li.classList.toggle('xp-' + k, status[j] === k);
        if (j === cur) li.setAttribute('aria-current', 'step');
        else li.removeAttribute('aria-current');
      });
      if (cur >= 0) cap.innerHTML = `<span class="xp-cap-n">${cur + 1}</span>` + steps[cur].innerHTML;
    };
    const choose = () => {
      for (const b of buttons) b.setAttribute('aria-pressed', String(b.dataset.scn === scn));
      for (const o of outs) o.classList.toggle('on', o.dataset.scn === scn);
    };
    let gen = 0;
    // Steps before `from` take their state at once; the rest, up to `upto`, play in turn
    const play = async (from, upto) => {
      running = false;
      reserve(false);
      const g = ++gen;
      running = true;
      lastUpto = upto;
      status.length = 0;
      stage.classList.remove('end');
      stage.classList.add('xp-snap');
      run.reset(scn);
      let last = -1;
      let stop = false;
      for (let i = 0; i < run.n && i <= upto && !stop; i++) {
        const snap = i < from;
        if (!snap && stage.classList.contains('xp-snap')) {
          void stage.offsetWidth;
          stage.classList.remove('xp-snap');
        }
        if (!snap) paint(i);
        const r = run.at(i, snap);
        status[i] = r.fail ? 'fail' : 'done';
        last = i;
        stop = !!r.stop;
        if (!snap) {
          await wait(r.ms);
          if (g !== gen) return;
        }
      }
      void stage.offsetWidth;
      stage.classList.remove('xp-snap');
      running = false;
      if (stop || last === run.n - 1) {
        for (let j = last + 1; j < run.n; j++) status[j] = 'skip';
        paint(-1);
        if (run.end) run.end();
        stage.classList.add('end');
        const out = outs.find((o) => o.dataset.scn === scn);
        cap.innerHTML = out ? out.innerHTML : '';
      } else {
        status[last] = undefined;
        paint(last);
      }
      reserve();
    };
    const start = (k) => (moving ? play(k || 0, Infinity) : play(Infinity, k ?? Infinity));
    for (const b of buttons) {
      b.addEventListener('click', () => {
        scn = b.dataset.scn;
        choose();
        start();
      });
    }
    again.addEventListener('click', () => start());
    steps.forEach((li, k) => li.addEventListener('click', () => start(k)));
    choose();
    reserve();
    if (document.fonts) document.fonts.ready.then(() => { measuredAt = -2; reserve(); });
    if (moving) {
      run.reset(scn);
      const io = new IntersectionObserver((entries) => {
        if (!entries.some((e) => e.isIntersecting)) return;
        io.disconnect();
        if (!gen) start();
      }, { threshold: 0.4 });
      io.observe(stage);
    } else start();
  }

  /* ------------------------------------------------------------------ paired bars
     A table marked data-chart="pairs" (per row: a label, two timings and their ratio, with the
     column names in its head) is also drawn as bars. Each pair is drawn to its own scale; the
     timings count up as the bars grow and the ratio lands last. A second measure draws the
     ratios on one scale. The table stays in the page for assistive technology, and the display
     buttons show it in place of the bars. The table's data attributes hold the chart's words:
     data-views and data-measures ("A · B" button pairs), data-legend (the two series),
     data-axis-time, data-axis-ratio and data-summary (the drawing's accessible description). */
  const numOf = (s) => parseFloat(String(s).replace(/,/g, ''));
  const fmt = (v, like) => {
    const d = ((/\.(\d+)/.exec(like) || [])[1] || '').length;
    return v.toLocaleString('en-US', { minimumFractionDigits: d, maximumFractionDigits: d });
  };
  const pair = (s, fallback) => {
    const a = String(s || '').split('·').map((x) => x.trim()).filter(Boolean);
    return a.length === 2 ? a : fallback;
  };
  const segment = (labels, pick) => {
    const g = make('div', 'bench-seg');
    const bs = labels.map((label, k) => {
      const b = make('button', '', label);
      b.type = 'button';
      b.setAttribute('aria-pressed', String(k === 0));
      b.addEventListener('click', () => {
        bs.forEach((x, j) => x.setAttribute('aria-pressed', String(j === k)));
        pick(k);
      });
      g.append(b);
      return b;
    });
    return g;
  };
  for (const table of $$('table[data-chart=pairs]')) {
    const heads = $$('thead th', table).map((th) => th.textContent.trim());
    const rows = $$('tbody tr', table).map((tr) => [$('th', tr), ...$$('td', tr)].map((c) => (c ? c.textContent.trim() : '')));
    if (heads.length < 4 || !rows.length || rows.some((r) => r.length < 4 || !(numOf(r[1]) > 0) || !(numOf(r[2]) > 0))) continue;
    const ds = table.dataset;
    const legend = pair(ds.legend, [heads[1], heads[2]]);
    const chart = make('div', 'bench');
    chart.dataset.measure = 'time';
    if (ds.summary) {
      chart.setAttribute('role', 'img');
      chart.setAttribute('aria-label', ds.summary);
    } else decor(chart);
    if (table.caption) chart.append(make('p', 'bench-cap', table.caption.textContent.trim()));
    const key = make('div', 'bench-key');
    legend.forEach((name, j) => {
      const k = make('span');
      k.append(make('i', j ? 'rs' : 'mk'), name);
      key.append(k);
    });
    const axis = make('p', 'bench-axis', ds.axisTime || '');
    chart.append(key, axis);
    const vals = [];
    const top = Math.max(...rows.map((r) => numOf(r[3]) || 0)) || 1;
    rows.forEach(([label, a, b, x], i) => {
      const row = make('div', 'bench-row');
      row.style.setProperty('--i', i);
      const max = Math.max(numOf(a), numOf(b));
      const bars = make('div', 'bench-bars');
      [[heads[1], a, 'mk'], [heads[2], b, 'rs']].forEach(([who, v, cls], j) => {
        const line = make('div', `bench-bar ${cls}`);
        line.style.setProperty('--j', j);
        const track = make('span', 'bench-track');
        const fill = make('i');
        fill.style.setProperty('--v', (numOf(v) / max).toFixed(4));
        track.append(fill);
        const out = make('b', 'bench-v', v);
        vals.push([out, v, i, j]);
        line.append(make('span', 'bench-who', who), track, out);
        bars.append(line);
      });
      const sp = make('div', 'bench-sp');
      const spTrack = make('span', 'bench-track');
      const spFill = make('i');
      spFill.style.setProperty('--v', ((numOf(x) || 0) / top).toFixed(4));
      spTrack.append(spFill);
      sp.append(spTrack, make('b', 'bench-v', x));
      const ratio = make('div', 'bench-x');
      ratio.append(make('b', '', x), make('small', '', heads[3]));
      row.append(make('div', 'bench-l', label), bars, sp, ratio);
      chart.append(row);
    });
    const replay = () => {
      if (!moving) return;
      chart.classList.remove('in');
      void chart.offsetWidth;
      chart.classList.add('in');
    };
    const tools = make('div', 'bench-tools');
    const measure = segment(pair(ds.measures, null) || [heads[1] + ' / ' + heads[2], heads[3]], (k) => {
      chart.dataset.measure = k ? 'ratio' : 'time';
      axis.textContent = (k ? ds.axisRatio : ds.axisTime) || '';
      replay();
    });
    const view = segment(pair(ds.views, ['Chart', 'Table']), (k) => {
      table.classList.toggle('bench-src', !k);
      chart.hidden = !!k;
      measure.hidden = !!k;
    });
    if (!ds.measures) measure.hidden = true;
    tools.append(view, measure);
    table.before(tools);
    table.after(chart);
    table.classList.add('bench-src');
    if (!moving) {
      chart.classList.add('in');
      continue;
    }
    const show = () => {
      chart.classList.add('in');
      for (const [el, v, i, j] of vals) {
        const target = numOf(v);
        const unit = v.replace(/^[\d,.]+/, '');
        const t0 = performance.now() + 150 + i * 160 + j * 100;
        el.textContent = fmt(0, v) + unit;
        const step = (now) => {
          const p = clamp((now - t0) / 1300, 0, 1);
          el.textContent = p >= 1 ? v : fmt(target * (1 - (1 - p) ** 4), v) + unit;
          if (p < 1) requestAnimationFrame(step);
        };
        requestAnimationFrame(step);
      }
    };
    const io = new IntersectionObserver((entries) => {
      if (!entries.some((e) => e.isIntersecting)) return;
      io.disconnect();
      show();
    }, { threshold: 0.3 });
    io.observe(chart);
  }

  /* ------------------------------------------------------------------ parallel loop
     figure.par holds schematic SVGs (.par-svg; the page shows a wide one or, on a narrow screen,
     a tall one) drawn at their end state, a list of the run's six steps (.par-steps) and, in a
     JSON script, the scenarios: whether the iterations are independent, whether there is enough
     work, and what to tell the reader. This adds a button per scenario. Choosing one marks each
     step passed (.is-ok), failed (.is-no) or skipped (.is-skip) and opens or shuts the gate;
     under .motion the steps light in turn and the words travel: through the gate and across the
     lanes together, or one after another along the single track. In each drawing word i starts
     in the i-th .par-in slot and ends where its .par-chip is drawn. */
  const parRig = (svg) => {
    const main = $('.par-main', svg);
    const chips = $$('.par-chip', svg);
    if (!main || !chips.length) return null;
    const ins = $$('.par-in', svg);
    const pos = chips.map((c) => {
      const m = /translate\(\s*([-\d.]+)[\s,]+([-\d.]+)\s*\)/.exec(c.getAttribute('transform') || '');
      return m ? [+m[1], +m[2]] : [0, 0];
    });
    const from = chips.map((c, i) => (ins[i] ? [+ins[i].getAttribute('x'), +ins[i].getAttribute('y')] : pos[i]));
    let pts = null;
    // Sampled when first needed, from whichever drawing is shown
    const sample = () => {
      if (pts) return pts;
      const at = (path, n) => {
        const L = path.getTotalLength();
        return Array.from({ length: n + 1 }, (_, k) => {
          const p = path.getPointAtLength((L * k) / n);
          return [p.x, p.y];
        });
      };
      const one = $('.par-one', svg);
      pts = { main: at(main, 1), lanes: $$('.par-lane', svg).map((p) => at(p, 24)), one: one ? at(one, 32) : null };
      return pts;
    };
    return { svg, chips, pos, from, sample };
  };
  // Keyframes at even speed: each offset is the distance travelled so far
  const frames = (list) => {
    const d = [0];
    for (let k = 1; k < list.length; k++) d.push(d[k - 1] + Math.hypot(list[k][0] - list[k - 1][0], list[k][1] - list[k - 1][1]));
    const total = d[d.length - 1] || 1;
    return list.map(([x, y], k) => ({ transform: `translate(${x.toFixed(1)}px,${y.toFixed(1)}px)`, offset: d[k] / total }));
  };
  for (const fig of $$('figure.par')) {
    let data = null;
    try {
      data = JSON.parse($('.par-data', fig).textContent);
    } catch (err) {
      data = null;
    }
    const sc = data && Array.isArray(data.scenarios) ? data.scenarios : [];
    const rigs = $$('.par-svg', fig).map(parRig).filter(Boolean);
    if (!sc.length || !rigs.length) continue;
    const steps = $$('.par-steps > li', fig);
    const ctl = make('div', 'par-ctl');
    ctl.setAttribute('role', 'group');
    nameGroup(ctl, fig.dataset.ctlLabel || data.label, fig.closest('section')?.querySelector('h2'));
    const buttons = sc.map((s) => {
      const b = make('button', '', s.label);
      b.type = 'button';
      b.dataset.key = s.key;
      ctl.append(b);
      return b;
    });
    const again = make('button', 'par-replay', data.replay || 'Replay');
    again.type = 'button';
    if (moving) ctl.append(again);
    const read = make('p', 'par-read');
    read.setAttribute('aria-live', 'polite');
    fig.prepend(ctl);
    ($('.par-race', fig) || rigs[rigs.length - 1].svg).after(read);
    let anims = [];
    let timers = [];
    let cur = sc[0];
    // Each step's outcome: the contract always holds; independence, then size, decide the split
    const verdicts = (s) => {
      const open = !!(s.independent && s.enough);
      return ['ok', s.independent ? 'ok' : 'no', !s.independent ? 'skip' : s.enough ? 'ok' : 'no', open ? 'ok' : 'skip', open ? 'ok' : 'skip', 'ok'];
    };
    const mark = (k, state) => {
      const li = steps[k];
      if (!li) return;
      for (const c of ['is-now', 'is-ok', 'is-no', 'is-skip']) li.classList.toggle(c, c === 'is-' + state);
    };
    const later = (ms, f) => timers.push(setTimeout(f, ms));
    const travel = (rig, open) => {
      let P;
      try {
        P = rig.sample();
      } catch (err) {
        return 0;
      }
      if (!rig.svg.getBoundingClientRect().width) return 0;
      const per = Math.ceil(rig.chips.length / Math.max(1, P.lanes.length));
      let end = 0;
      rig.chips.forEach((c, i) => {
        const w2 = (+c.getAttribute('width') || 0) / 2;
        const h2 = (+c.getAttribute('height') || 0) / 2;
        const at = (p) => [p[0] - w2, p[1] - h2];
        let path;
        let delay;
        let ms;
        if (open && P.lanes.length) {
          const lane = Math.min(P.lanes.length - 1, Math.floor(i / per));
          path = [rig.from[i], at(P.main[0]), ...P.lanes[lane].map(at), rig.pos[i]];
          delay = 900 + (i % per) * 230 + lane * 40;
          ms = 1250;
        } else if (P.one) {
          path = [rig.from[i], at(P.main[0]), ...P.one.map(at), rig.pos[i]];
          delay = 900 + i * 170;
          ms = 1150;
        } else return;
        end = Math.max(end, delay + ms);
        anims.push(c.animate(frames(path), { duration: ms, delay, easing: 'cubic-bezier(.45,.05,.3,1)', fill: 'backwards' }));
      });
      return end;
    };
    const set = (s, animate) => {
      cur = s;
      for (const a of anims) a.cancel();
      for (const t of timers) clearTimeout(t);
      anims = [];
      timers = [];
      const open = !!(s.independent && s.enough);
      const v = verdicts(s);
      fig.dataset.scn = s.key;
      read.textContent = s.read || '';
      for (const b of buttons) b.setAttribute('aria-pressed', String(b.dataset.key === s.key));
      fig.classList.remove('par-go');
      for (const r of rigs) for (const c of r.chips) c.style.transform = '';
      if (!animate) {
        fig.classList.toggle('shut', !open);
        v.forEach((state, k) => mark(k, state));
        return;
      }
      fig.classList.add('shut');
      steps.forEach((li, k) => mark(k, null));
      void fig.offsetWidth;
      fig.classList.add('par-go');
      // The checks take a quarter second each; the gate answers after the third
      [0, 1, 2].forEach((k) => {
        later(k * 250, () => mark(k, 'now'));
        later(k * 250 + 230, () => mark(k, v[k]));
      });
      later(700, () => fig.classList.toggle('shut', !open));
      const end = Math.max(...rigs.map((r) => travel(r, open))) || 2900;
      if (open) {
        later(750, () => mark(3, 'now'));
        later(900, () => {
          mark(3, 'ok');
          mark(4, 'now');
        });
        later(end - 250, () => mark(4, 'ok'));
      } else {
        later(750, () => {
          mark(3, 'skip');
          mark(4, 'skip');
        });
      }
      later(open ? end - 250 : 900, () => mark(5, 'now'));
      later(end, () => mark(5, 'ok'));
    };
    for (const b of buttons) {
      b.addEventListener('click', () => set(sc.find((s) => s.key === b.dataset.key) || sc[0], moving));
    }
    again.addEventListener('click', () => set(cur, true));
    if (!moving) {
      set(cur, false);
      continue;
    }
    // Until it is seen: the words wait at the start, the gate is shut and no step has run.
    set(cur, false);
    fig.classList.add('shut');
    steps.forEach((li, k) => mark(k, null));
    for (const r of rigs) r.chips.forEach((c, i) => { c.style.transform = `translate(${r.from[i][0]}px,${r.from[i][1]}px)`; });
    const startIO = new IntersectionObserver((entries) => {
      if (!entries.some((e) => e.isIntersecting)) return;
      startIO.disconnect();
      set(cur, true);
    }, { threshold: 0.35 });
    // Watch the drawings, not the whole figure: on a phone the figure is taller than the screen
    for (const r of rigs) startIO.observe(r.svg);
    new IntersectionObserver(([e]) => {
      fig.classList.toggle('par-paused', !e.isIntersecting);
      for (const a of anims) {
        if (!e.isIntersecting && a.playState === 'running') a.pause();
        else if (e.isIntersecting && a.playState === 'paused') a.play();
      }
    }).observe(fig);
  }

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
    ['.note, .limits, main .command', 'reveal', 'up'],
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
    ['.use', 'stagger', 'rise', { gap: 120 }],
    ['.chart, .route, .road, .tags, main .saw', 'in', ''],
    ['.glance', 'stagger', 'up', { gap: 110 }],
    ['.why-grid', 'stagger', 'noren', { gap: 90 }],
    ['.tour, .par, .faq, .not-yet', 'reveal', 'up'],
    ['.path', 'stagger', 'right', { gap: 90 }],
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
      if (value === 'rise' || value === 'flip' || value === 'noren') {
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
  const counters = $$('.findings b, .glance b, .chart .num.p b, .ofuda .big').map((el) => {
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
     Each command types itself out, with any continuation lines; each line of output follows,
     and a fresh prompt waits. The terminal then gains .done. */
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
    let more = false; // the last command ended with a backslash and continues on this line
    const steps = lines.map((ln) => {
      const typed = [];
      const cmd = more || !!ln.querySelector('.p');
      more = cmd && /\\\s*$/.test(ln.textContent);
      if (cmd) {
        const tw = document.createTreeWalker(ln, NodeFilter.SHOW_TEXT);
        for (let t; (t = tw.nextNode());) {
          if (!t.parentElement.closest('.p')) typed.push({ t, full: t.data });
        }
        for (const x of typed) x.t.data = '';
      }
      return { ln, cmd, typed };
    });
    if (lines[0]) {
      lines[0].classList.add('on');
      lines[0].append(caret);
    }
    pre.classList.add('typing');
    return { pre, steps, end, caret };
  });
  async function play(term) {
    const { pre, steps, end, caret } = term;
    await wait(600);
    let after = false; // output has been shown since the last command
    for (const { ln, cmd, typed } of steps) {
      if (cmd) {
        if (after) await wait(380);
        after = false;
        ln.classList.add('on');
        ln.append(caret);
        for (const { t, full } of typed) {
          t.after(caret);
          for (let i = 1; i <= full.length; i++) {
            t.data = full.slice(0, i);
            await wait(16 + Math.random() * 40);
          }
        }
        await wait(/\\\s*$/.test(ln.textContent) ? 60 : 420);
      } else {
        after = true;
        await wait((ln.querySelector('.ok') ? 240 : ln.querySelector('.cmp') ? 110 : 60) + Math.random() * 60);
        ln.classList.add('on');
        ln.append(caret);
      }
    }
    await wait(300);
    end.classList.add('on');
    end.append(caret);
    const box = pre.closest('.term');
    if (box) box.classList.add('done');
    // The closing invitation takes its seal when its program has run.
    const cta = pre.closest('.cta');
    if (cta) cta.classList.add('sealed');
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

  root.classList.add('ready');
  kick();
})();
