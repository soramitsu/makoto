/* kamotsu.io's own behaviour and motion, with kamotsu.css. Load it with `defer` after ui.js,
   motion.js and catalogue.js; it adds to what they build and needs nothing else.

   The page is complete without it. This script:
   - scrolls smoothly to a place on the page when a link in it is followed (#quickstart, #faq,
     #cmd-check, #lib-norito, …) and holds it below the sticky header while the catalogue and the
     entrances settle, until the reader scrolls, types or touches (window.Kamotsu.land). On
     arrival at a URL fragment it only prepares the target (the catalogue shows a hidden crate);
     ui.js settles the scroll position once the page has loaded;
   - plays the quickstart as a manifest: each command lights up, its recorded output prints and
     its line is ticked off, and the sheet is stamped when the release verifies;
   - sets down a release crate beside 貨 in the hero, stamps it with its proof count and seals it;
   - weighs the release in the verify explainer when its run ends: level and sealed with 貨 when
     verification passes, tipped and refused in the two tampered scenarios;
   - stamps 現在地 ("you are here") on the current milestone of the registry route;
   - lets each table of the manifest explain itself on hover and focus by lighting the point
     that describes it.
   Under html.still everything takes its end state at once and nothing moves. Only transform and
   opacity change, and nothing starts hidden until this script has armed it. */
(() => {
  'use strict';
  const root = document.documentElement;
  const moving = root.classList.contains('motion');
  const $ = (s, r = document) => r.querySelector(s);
  const $$ = (s, r = document) => [...r.querySelectorAll(s)];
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
  const safe = (name, f) => {
    try {
      f();
    } catch (err) {
      console.error(`kamotsu.js: ${name}`, err);
    }
  };
  const wait = (ms) => new Promise((r) => setTimeout(r, ms));
  const io = 'IntersectionObserver' in window;
  // Run f once when el is at least `share` on screen; at once under .still or without observers.
  const whenSeen = (el, f, share = 0.35) => {
    if (!moving || !io) return f(true);
    const o = new IntersectionObserver((entries) => {
      if (!entries.some((e) => e.isIntersecting)) return;
      o.disconnect();
      f(false);
    }, { threshold: share });
    o.observe(el);
  };
  const K = (window.Kamotsu = window.Kamotsu || {});

  /* ------------------------------------------------------------------ landing
     A link followed within the page: find the target (the catalogue first reveals a hidden
     crate), scroll to it, and keep it there on every frame until the page has been still for a
     while or the reader acts. Positions come from offsetTop, which ignores the transforms of
     entrance animations. */
  safe('landing', () => {
    const docTop = (el) => {
      let y = 0;
      for (let e = el; e; e = e.offsetParent) y += e.offsetTop;
      return y;
    };
    const px = (v) => parseFloat(v) || 0;
    const want = (el) => {
      const y = docTop(el) - px(getComputedStyle(root).scrollPaddingTop) - px(getComputedStyle(el).scrollMarginTop);
      return Math.round(Math.max(0, Math.min(y, root.scrollHeight - innerHeight)));
    };
    const resolve = (id) => {
      if (!id) return null;
      // A shelf heading's own anchor (#cat-x-h, added by ui.js) means the shelf.
      if (/^cat-.+-h$/.test(id)) id = id.slice(0, -2);
      if (/^(lib|cat)-/.test(id) && K.catalogue) {
        const t = K.catalogue.prepare(id);
        if (t) return t;
      }
      const el = document.getElementById(id);
      if (!el) return null;
      for (let d = el.closest('details'); d; d = d.parentElement.closest('details')) d.open = true;
      return { el, after: () => {} };
    };
    let loaded = document.readyState === 'complete';
    addEventListener('load', () => { loaded = true; }, { once: true });
    let hold = null;
    let raf = 0;
    const release = () => {
      hold = null;
      cancelAnimationFrame(raf);
      raf = 0;
    };
    for (const t of ['wheel', 'touchstart', 'keydown', 'pointerdown']) {
      addEventListener(t, (e) => {
        if (hold && performance.now() - hold.t0 > 60 && !(e.type === 'keydown' && e.key === 'Shift')) release();
      }, { passive: true, capture: true });
    }
    const tick = () => {
      raf = 0;
      if (!hold) return;
      const now = performance.now();
      const w = want(hold.el);
      if (w !== hold.w) {
        hold.w = w;
        hold.changed = now;
      }
      if (hold.smooth) {
        // Follow a moving target with a fresh smooth scroll; hand over once it arrives or stalls.
        if (Math.abs(w - hold.target) > 2) {
          hold.target = w;
          scrollTo({ top: w, behavior: 'smooth' });
        }
        if (scrollY !== hold.lastY) {
          hold.lastY = scrollY;
          hold.moved = now;
        }
        if (Math.abs(scrollY - w) < 1.5 || now - hold.moved > 240) hold.smooth = false;
      } else if (Math.abs(scrollY - w) > 1) {
        scrollTo({ top: w, behavior: 'instant' });
      }
      const quiet = now - hold.changed > 1200 && !hold.smooth;
      if (now > hold.deadline || (loaded && quiet && now > hold.min)) {
        release();
        return;
      }
      raf = requestAnimationFrame(tick);
    };
    // A row, a point or a question that a link names flashes once.
    const flash = (el) => {
      if (!el || !el.matches('tr, .points li, details')) return;
      el.classList.remove('k-flash');
      void el.offsetWidth;
      el.classList.add('k-flash');
      setTimeout(() => el.classList.remove('k-flash'), 2400);
    };
    // Scroll to the element named by id. Returns false when there is no such place.
    const land = (id, { smooth = false } = {}) => {
      const t = resolve(id);
      if (!t || !t.el) return false;
      release();
      const now = performance.now();
      const w = want(t.el);
      smooth = smooth && moving;
      hold = { el: t.el, w, target: w, changed: now, t0: now, smooth, lastY: scrollY, moved: now, min: now + 600, deadline: now + 5000 };
      scrollTo({ top: w, behavior: smooth ? 'smooth' : 'instant' });
      t.after(smooth);
      flash(t.el);
      raf = requestAnimationFrame(tick);
      return true;
    };
    K.land = (id, opt) => land(id, opt);

    // Links within the page scroll smoothly (under .motion) and keep their target in place. The
    // target takes the focus, as a followed fragment link would give it.
    const focusOn = (el) => {
      if (!el || el === document.activeElement) return;
      if (!el.matches('a[href], button, input, select, textarea, summary, [tabindex]')) el.setAttribute('tabindex', '-1');
      el.focus({ preventScroll: true });
    };
    document.addEventListener('click', (e) => {
      if (e.defaultPrevented || e.button !== 0 || e.metaKey || e.ctrlKey || e.shiftKey || e.altKey) return;
      const a = e.target.closest && e.target.closest('a[href*="#"]');
      if (!a || (a.target && a.target !== '_self')) return;
      const url = new URL(a.href, location.href);
      if (url.origin !== location.origin || url.pathname !== location.pathname || url.search !== location.search) return;
      let id = '';
      try { id = decodeURIComponent(url.hash.slice(1)); } catch { return; }
      if (!id) return;
      if (!document.getElementById(id) && !(/^(lib|cat)-/.test(id) && K.catalogue)) return;
      e.preventDefault();
      if (location.hash !== url.hash) history.pushState(history.state, '', url.hash);
      if (land(id, { smooth: true }) && hold) focusOn(document.getElementById(id) || hold.el);
    });
    addEventListener('hashchange', () => {
      let id = '';
      try { id = decodeURIComponent(location.hash.slice(1)); } catch { return; }
      land(id, { smooth: true });
    });

    // On arrival ui.js opens the details around the target and scrolls to it once the page has
    // loaded. A #lib- or #cat- target needs the catalogue to show it first; a row, a point or a
    // question flashes once.
    if (location.hash.length > 1) {
      let id = '';
      try { id = decodeURIComponent(location.hash.slice(1)); } catch { id = ''; }
      if (/^cat-.+-h$/.test(id)) id = id.slice(0, -2);
      const t = /^(lib|cat)-/.test(id) && K.catalogue ? K.catalogue.prepare(id) : null;
      if (t) t.after(false);
      else flash(document.getElementById(id));
    }
  });

  /* ------------------------------------------------------------------ quickstart */
  safe('quickstart', () => {
    const sheet = $('.qs-sheet');
    const code = $('#qs-commands code');
    if (!sheet || !code) return;
    const steps = $$('.qs-step', sheet);
    // One span per command line, after ui.js has coloured them.
    code.innerHTML = code.innerHTML.split('\n').map((l) => `<span class="qs-ln">${l}</span>`).join('');
    const lines = $$('.qs-ln', code);
    // One span per output line.
    for (const c of $$('.qs-out code', sheet)) {
      c.innerHTML = c.innerHTML.split('\n').map((l) => `<span class="qs-oln">${l || ' '}</span>`).join('');
    }
    if (!moving || lines.length !== steps.length) return;
    sheet.classList.add('qs-armed');
    code.closest('.qs-cmds').classList.add('qs-armed');
    whenSeen(sheet, async () => {
      await wait(250);
      for (let i = 0; i < steps.length; i++) {
        const li = steps[i];
        lines.forEach((l, j) => l.classList.toggle('run', j === i));
        li.classList.add('now');
        await wait(420);
        const outs = $$('.qs-oln', li);
        for (const o of outs) {
          o.classList.add('on');
          await wait(210);
        }
        await wait(outs.length ? 160 : 260);
        li.classList.remove('now');
        li.classList.add('done');
        lines[i].classList.remove('run');
        lines[i].classList.add('ran');
        await wait(260);
      }
      sheet.classList.add('sealed');
    }, 0.3);
  });

  /* ------------------------------------------------------------------ the release crate in the hero */
  safe('hero crate', () => {
    const banner = $('.hero .banner');
    if (!banner) return;
    const crate = decor(make('div', 'kc'));
    const box = make('div', 'kc-box');
    const label = make('span', 'kc-label');
    label.append(make('b', null, 'transfer'), make('span', null, '0.1.0'));
    const stamp = make('span', 'kc-stamp');
    stamp.append(make('b', null, '28'), make('small', null, 'proofs'));
    const seal = make('span', 'kc-seal', '貨');
    seal.lang = 'ja';
    box.append(label, stamp, seal);
    crate.append(make('i', 'kc-shadow'), box);
    banner.append(crate);
    if (!moving) return;
    crate.classList.add('kc-armed');
    whenSeen(banner, async () => {
      await wait(1500);
      crate.classList.add('kc-drop');
      await wait(720);
      crate.classList.add('kc-stamped');
      await wait(520);
      crate.classList.add('kc-sealed');
    }, 0.2);
  });

  /* ------------------------------------------------------------------ the release on the scale */
  safe('weighing', () => {
    const stage = $('.xp[data-xp=verify] .xp-stage');
    if (!stage) return;
    const scale = decor(make('div', 'kw'));
    const beam = make('div', 'kw-beam');
    const pan = (side) => {
      const p = make('div', `kw-pan ${side}`);
      p.append(make('i', 'kw-load'));
      return p;
    };
    beam.append(pan('l'), pan('r'));
    const seal = make('span', 'kw-seal', '貨');
    seal.lang = 'ja';
    scale.append(make('i', 'kw-post'), beam, seal);
    stage.append(scale);
    const update = () => {
      const end = stage.classList.contains('end');
      const scn = stage.dataset.scn || 'ok';
      scale.classList.toggle('weighed', end);
      scale.classList.toggle('pass', end && scn === 'ok');
      scale.classList.toggle('fail', end && scn !== 'ok');
      scale.dataset.scn = scn;
    };
    new MutationObserver(update).observe(stage, { attributes: true, attributeFilter: ['class', 'data-scn'] });
    update();
  });

  /* ------------------------------------------------------------------ you are here */
  safe('route', () => {
    const here = $('.road .genzai');
    if (!here) return;
    if (!moving) return;
    here.classList.add('armed');
    whenSeen(here.closest('.road') || here, async () => {
      await wait(1100);
      here.classList.add('stamped');
    }, 0.4);
  });

  /* ------------------------------------------------------------------ manifest keys */
  safe('manifest', () => {
    const box = $('.manifest');
    if (!box) return;
    const groups = $$('.mf-t[data-pt]', box);
    if (!groups.length) return;
    const tip = decor(make('div', 'mf-tip'));
    box.append(tip);
    let cur = null;
    const on = (g) => {
      if (g === cur) return;
      off();
      const pt = document.getElementById(g.dataset.pt);
      if (!pt) return;
      cur = g;
      for (const x of groups) x.classList.toggle('on', x.dataset.pt === g.dataset.pt);
      pt.classList.add('on');
      // On a narrow page the point may be out of sight: show its words beside the table.
      const r = pt.getBoundingClientRect();
      if (r.top >= 64 && r.bottom <= innerHeight) return;
      tip.innerHTML = pt.innerHTML;
      const b = box.getBoundingClientRect();
      const t = g.getBoundingClientRect();
      const w = Math.min(340, b.width - 16);
      tip.style.width = `${w}px`;
      const x = Math.max(8, Math.min(t.left - b.left, b.width - w - 8));
      const below = t.bottom - b.top + 10;
      tip.style.translate = `${Math.round(x)}px ${Math.round(below)}px`;
      tip.classList.add('on');
    };
    const off = () => {
      if (!cur) return;
      for (const x of groups) x.classList.remove('on');
      for (const p of $$('.points .on', box)) p.classList.remove('on');
      tip.classList.remove('on');
      cur = null;
    };
    for (const g of groups) {
      g.addEventListener('pointerenter', () => on(g));
      g.addEventListener('pointerleave', off);
      g.addEventListener('focusin', () => on(g));
      g.addEventListener('focusout', off);
    }
    addEventListener('keydown', (e) => {
      if (e.key === 'Escape') off();
    });
  });
})();
