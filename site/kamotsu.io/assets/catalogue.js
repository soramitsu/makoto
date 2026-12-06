/* The library catalogue on kamotsu.io: search, category filters, shareable views, deep links,
   copyable dependency lines and the catalogue's motion. Styles are in catalogue.css.

   The catalogue markup is generated into index.html by site/tools/build_catalogue.py and is
   complete without this script: every crate is shown with its implemented surface, and the chips
   are links to the shelves. This script reads that markup and nothing else. It:
   - turns the chips into filter buttons whose counts follow the search, shows the search box
     (focused by "/", cleared by Escape) and keeps ?q= and ?cat= in the address bar;
   - shows a collapsed view of each long shelf until a search, a category or "Show N more" asks
     for the rest, and announces the number of matches politely;
   - prepares the page for #lib-<name> and #cat-<id> links, clearing any filter that hides the
     crate (window.Kamotsu.catalogue.prepare); kamotsu.js scrolls to a followed link and ui.js
     to the fragment the page was opened at;
   - copies each library's dependency line and collapses its implemented surface behind Details.
   Its interface strings come from catalogue.json, through the #catalogue-strings block.
   Under html.motion crates are set down as they scroll into view, a change of filter moves the
   crates that stay (FLIP) and lifts away those that go, the count rolls and a copy is stamped.
   Under html.still the same states appear without movement. */
(() => {
  'use strict';
  const cat = document.getElementById('catalogue');
  if (!cat) return;
  const root = document.documentElement;
  const moving = root.classList.contains('motion') && typeof cat.animate === 'function';
  const EASE = 'cubic-bezier(.16,1,.3,1)';
  const $ = (s, r = cat) => r.querySelector(s);
  const $$ = (s, r = cat) => [...r.querySelectorAll(s)];
  const make = (tag, cls, text) => {
    const e = document.createElement(tag);
    if (cls) e.className = cls;
    if (text != null) e.textContent = text;
    return e;
  };
  const svg = (paths, cls) => {
    const s = document.createElementNS('http://www.w3.org/2000/svg', 'svg');
    s.setAttribute('viewBox', '0 0 24 24');
    s.setAttribute('aria-hidden', 'true');
    if (cls) s.setAttribute('class', cls);
    s.innerHTML = paths;
    return s;
  };
  // Interface strings, from catalogue.json by way of the generated #catalogue-strings block.
  const T = {
    count_one: '{count} library', count_other: '{count} libraries',
    empty: 'No matching libraries. Try another search term or select All.',
    copy_done: 'Copied', copy_done_said: 'Code copied to clipboard.',
    copy_selected: 'Selected', copy_selected_said: 'The code is selected. Copy it to your clipboard.',
    copy_failed: 'Couldn’t copy', copy_failed_said: 'Select the code and copy it manually.',
    show_more: 'Show {count} more', show_more_sr: ' in {label}', filter_group: 'Filter by category',
    search_label: 'Search libraries', search_hint: 'Search by package name or operation',
  };
  try {
    Object.assign(T, JSON.parse(document.getElementById('catalogue-strings').textContent));
  } catch { /* the defaults above are the same strings */ }
  const fill = (t, v) => t.replace(/\{(\w+)\}/g, (m, k) => (k in v ? v[k] : m));
  const counted = (n) => fill(n === 1 ? T.count_one : T.count_other, { count: n });

  const total = Number(cat.dataset.total) || 0;
  const bar = $('.filters');
  const searchBox = $('.search');
  const input = $('#lib-q');
  const nav = $('.chips');
  const countEl = $('#lib-count');
  const emptyEl = $('#lib-empty');
  const shelvesEl = $('#libs');
  if (!bar || !input || !nav || !countEl || !emptyEl || !shelvesEl) return;
  const wide = matchMedia('(min-width: 1000px)');

  /* ---------------------------------------------------------------- read the page */
  // A heading's words, without the anchor link ui.js may have added to it.
  const headingText = (h) => {
    const c = h.cloneNode(true);
    for (const a of c.querySelectorAll('a, .ui-sr')) a.remove();
    return c.textContent.replace(/\s+/g, ' ').trim();
  };
  const shelves = $$('.shelf').map((el) => ({
    el,
    id: el.dataset.cat,
    head: $('.shelf-head', el),
    ul: $('.crates', el),
    label: headingText($('h3', el)),
    items: [],
    open: false,
  }));
  const shelfById = new Map(shelves.map((s) => [s.id, s]));
  const chipLabel = new Map($$('.chip', nav).map((a) => [a.dataset.cat, a.firstChild.textContent.trim()]));
  // A query word matches anywhere in a library's name or repository, and at the start of a word in
  // its descriptions, so that "sha" finds SHA-256 but not "handshake". Hyphens and underscores
  // are interchangeable.
  const norm = (s) => s.toLowerCase().replace(/-/g, '_');
  const tokens = (s) => s.toLowerCase().replace(/[^a-z0-9]+/g, ' ').trim();

  const items = $$('.pkg').map((el) => {
    const shelf = shelfById.get(el.dataset.cat);
    const link = $('h4 a', el);
    const desc = $('.lib p', el);
    const more = $('.pkg-more', el);
    const surface = more && $('dd', more);
    const name = el.id.slice('lib-'.length);
    const it = {
      el, name, shelf, link, desc, more, surface,
      copy: $('.pkg-copy', el),
      toggle: $('.pkg-toggle', el),
      parts: [link, desc, surface].filter(Boolean).map((p) => [p, p.innerHTML]),
      marked: false,
      nameHay: norm(`${name} ${link.getAttribute('href').split('/').pop()}`),
      textHay: ` ${tokens([desc.textContent, surface ? surface.textContent : '', shelf.label,
        chipLabel.get(shelf.id) || ''].join(' '))}`,
      hit: true, next: true, on: true, landed: false,
    };
    shelf.items.push(it);
    return it;
  });
  const itemOf = new Map(items.map((it) => [it.el, it]));
  const itemByName = new Map(items.map((it) => [it.name, it]));

  /* ---------------------------------------------------------------- build the controls */
  // Chips: links to the shelves become filter buttons.
  const group = make('div', 'chips');
  group.setAttribute('role', 'group');
  group.setAttribute('aria-label', T.filter_group);
  const chips = $$('.chip', nav).map((a) => {
    const b = make('button', 'chip');
    b.type = 'button';
    b.dataset.cat = a.dataset.cat;
    b.append(a.firstChild.textContent.trim() + ' ');
    const small = make('small', null, a.querySelector('small').textContent);
    b.append(small);
    b.setAttribute('aria-pressed', 'false');
    group.append(b);
    return { el: b, id: a.dataset.cat, small, base: small.textContent };
  });
  nav.replaceWith(group);

  // The count becomes a readout whose digits roll; a hidden status line speaks for it. At rest
  // the number is plain text, so a roll never leaves a digit half way between two others.
  const digits = String(total).length;
  const strips = [];
  countEl.textContent = '';
  countEl.classList.add('readout');
  countEl.setAttribute('aria-hidden', 'true');
  const odo = make('span', 'odo');
  const odoText = make('span', 'odo-t', String(total));
  const roll = make('span', 'odo-roll');
  for (let i = 0; i < digits; i++) {
    const d = make('span', 'odo-d');
    const s = make('span', 'odo-s');
    for (const ch of '\u00a00123456789') s.append(make('i', null, ch));
    d.append(s);
    roll.append(d);
    strips.push(s);
  }
  odo.append(odoText, roll);
  // The words after the number, from the count strings: "{count} libraries".
  const word = make('span', 'rl', counted(total).split(String(total))[1] || '');
  countEl.append(odo, word);
  const status = make('p', 'sr');
  status.id = 'lib-status';
  status.setAttribute('role', 'status');
  bar.append(status);
  const notice = make('p', 'sr');
  notice.setAttribute('role', 'status');
  cat.append(notice);
  input.setAttribute('aria-describedby', 'lib-status');
  searchBox.hidden = false;

  // Each crate: a copy button, and its surface behind Details.
  const COPY = '<rect x="8" y="8" width="12" height="12" rx="2"/><path d="M16 8V5a1 1 0 0 0-1-1H5a1 1 0 0 0-1 1v10a1 1 0 0 0 1 1h3"/>';
  const CHEVRON = '<path d="m6 9 6 6 6-6"/>';
  for (const it of items) {
    if (it.copy) {
      it.copy.prepend(svg(COPY));
      it.copy.hidden = false;
    }
    if (it.toggle && it.more) {
      it.toggle.append(svg(CHEVRON));
      it.toggle.setAttribute('aria-expanded', 'false');
      it.toggle.hidden = false;
      it.more.hidden = true;
    }
  }

  // The rest of a collapsed shelf waits behind an open slot at its end.
  for (const s of shelves) {
    const li = make('li', 'more-slot off');
    li.setAttribute('role', 'none');
    const b = make('button', 'shelf-more');
    b.type = 'button';
    const big = make('b');
    big.setAttribute('aria-hidden', 'true');
    const say = make('span');
    b.append(big, say, make('span', 'sr', fill(T.show_more_sr, { label: s.label })));
    li.append(b);
    s.ul.append(li);
    s.slot = li;
    s.slotBig = big;
    s.slotSay = say;
    s.rest = -1;
    b.addEventListener('click', () => {
      const firstHidden = s.items.find((it) => it.hit && !it.next);
      s.open = true;
      render({ scroll: false });
      if (firstHidden) firstHidden.link.focus({ preventScroll: true });
    });
  }

  // An empty crate for the empty state.
  emptyEl.prepend(svg('<path d="M3 9.5 12 6l9 3.5v8L12 21l-9-3.5z"/><path d="M3 9.5 12 13l9-3.5M12 13v8"/><path d="M3 9.5 1 6.8 10 3.2l2 2.8M21 9.5l2-2.7-9-3.6-2 2.8"/>'));
  const emptyText = $('p', emptyEl);

  cat.classList.add('js');

  /* ---------------------------------------------------------------- state */
  const state = { q: '', cat: '' };
  {
    const p = new URLSearchParams(location.search);
    state.q = (p.get('q') || '').slice(0, 120);
    state.cat = shelfById.has(p.get('cat')) ? p.get('cat') : '';
    input.value = state.q;
  }
  let keep = 6; // crates a collapsed shelf shows
  const measureKeep = () => {
    const s = shelves.find((x) => !x.el.classList.contains('off')) || shelves[0];
    const n = getComputedStyle(s.ul).gridTemplateColumns.split(' ').filter((x) => x && x !== 'none').length || 1;
    // Two full rows; the slot for the rest starts the third.
    keep = 2 * n;
  };
  const words = () => norm(state.q).split(/\s+/).filter((w) => /[a-z0-9]/.test(w));
  const matches = (it, w) => it.nameHay.includes(w) || it.textHay.includes(` ${tokens(w)}`);

  function compute() {
    const ws = words();
    const filtering = ws.length > 0 || state.cat !== '';
    const counts = new Map();
    let all = 0;
    for (const it of items) {
      it.hit = ws.every((w) => matches(it, w));
      if (it.hit) {
        all++;
        counts.set(it.shelf.id, (counts.get(it.shelf.id) || 0) + 1);
      }
    }
    let shown = 0;
    for (const s of shelves) {
      const inCat = !state.cat || s.id === state.cat;
      const hits = inCat ? s.items.filter((it) => it.hit) : [];
      const collapse = !filtering && !s.open && hits.length > keep + 1;
      for (const it of s.items) it.next = false;
      hits.forEach((it, i) => { it.next = !collapse || i < keep; });
      s.next = hits.length > 0;
      s.restNext = collapse ? hits.length - keep : 0;
      shown += hits.length;
    }
    return { ws, counts, all, shown };
  }

  function apply(info) {
    for (const it of items) {
      it.on = it.next;
      it.el.classList.toggle('off', !it.on);
    }
    for (const s of shelves) {
      s.el.classList.toggle('off', !s.next);
      s.slot.classList.toggle('off', !s.restNext);
      if (s.restNext && s.rest !== s.restNext) {
        s.rest = s.restNext;
        s.slotBig.textContent = `+${s.rest}`;
        s.slotSay.textContent = fill(T.show_more, { count: s.rest });
      }
    }
    for (const c of chips) {
      c.el.setAttribute('aria-pressed', String(c.id === state.cat));
      const n = info.ws.length ? (c.id ? info.counts.get(c.id) || 0 : info.all) : null;
      const text = n == null ? c.base : String(n);
      if (c.small.textContent !== text) c.small.textContent = text;
      c.el.classList.toggle('none', n === 0);
    }
    emptyEl.hidden = info.shown > 0;
    if (!info.shown) emptyText.textContent = T.empty;
    highlight(info.ws);
    setOdo(info.shown);
  }

  /* ---------------------------------------------------------------- highlight */
  const escRe = (s) => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
  // re has two groups: what precedes the match, which stays as it is, and the match.
  function markText(el, re) {
    const walker = document.createTreeWalker(el, NodeFilter.SHOW_TEXT);
    const nodes = [];
    while (walker.nextNode()) nodes.push(walker.currentNode);
    let any = false;
    for (const node of nodes) {
      const t = node.nodeValue;
      re.lastIndex = 0;
      let m;
      let last = 0;
      let frag = null;
      while ((m = re.exec(t))) {
        if (!m[2]) { re.lastIndex++; continue; }
        const at = m.index + m[1].length;
        frag = frag || document.createDocumentFragment();
        frag.append(t.slice(last, at), make('mark', null, m[2]));
        last = at + m[2].length;
      }
      if (frag) {
        frag.append(t.slice(last));
        node.replaceWith(frag);
        any = true;
      }
    }
    return any;
  }
  function highlight(ws) {
    const inName = ws.length ? new RegExp(`()(${ws.map((w) => escRe(w).replace(/_/g, '[-_]')).join('|')})`, 'gi') : null;
    const inText = ws.length
      ? new RegExp(`(^|[^a-z0-9])(${ws.map((w) => tokens(w).split(' ').map(escRe).join('[^a-z0-9]+')).join('|')})`, 'gi')
      : null;
    const re = inName;
    for (const it of items) {
      if (it.marked) {
        for (const [el, html] of it.parts) el.innerHTML = html;
        it.marked = false;
      }
      let deep = false;
      if (re && it.on) {
        for (const [el] of it.parts) {
          const any = markText(el, el === it.link ? inName : inText);
          if (el === it.surface) deep = any;
        }
        it.marked = true;
      }
      if (it.toggle) it.toggle.classList.toggle('hit', deep && it.more.hidden);
    }
  }

  /* ---------------------------------------------------------------- the readout and status */
  let odoShown = total;
  let odoTimer = 0;
  const place = (v) => {
    const s = String(v).padStart(digits, ' ');
    strips.forEach((strip, i) => strip.style.setProperty('--v', s[i] === ' ' ? 0 : Number(s[i]) + 1));
  };
  function setOdo(n) {
    word.textContent = counted(n).split(String(n))[1] || '';
    if (n === odoShown) return;
    clearTimeout(odoTimer);
    if (!moving) {
      odoText.textContent = String(n);
      odoShown = n;
      return;
    }
    // Put the strips at the number on show without moving, swap them in for the text, then roll.
    if (!odo.classList.contains('rolling')) {
      roll.classList.add('snap');
      place(odoShown);
      void roll.offsetWidth;
      roll.classList.remove('snap');
      odo.classList.add('rolling');
    }
    requestAnimationFrame(() => place(n));
    odoShown = n;
    odoTimer = setTimeout(() => {
      odoText.textContent = String(n);
      odo.classList.remove('rolling');
    }, 640);
  }
  let statusTimer = 0;
  function speak(info, delay) {
    clearTimeout(statusTimer);
    statusTimer = setTimeout(() => {
      status.textContent = info.shown ? counted(info.shown) : T.empty;
    }, delay);
  }
  let noticeTimer = 0;
  const say = (text) => {
    notice.textContent = '';
    clearTimeout(noticeTimer);
    noticeTimer = setTimeout(() => { notice.textContent = text; }, 60);
  };

  /* ---------------------------------------------------------------- scrolling */
  const navEl = document.querySelector('.nav');
  const navH = () => (navEl ? navEl.getBoundingClientRect().height : 60);
  let stick = 84;
  // The crate's place in the page, ignoring any transform it is animating.
  const docTop = (el) => {
    let y = 0;
    for (let e = el; e; e = e.offsetParent) y += e.offsetTop;
    return y;
  };
  function updateStick() {
    const barH = wide.matches ? 0 : Math.round(bar.getBoundingClientRect().height);
    stick = Math.round(navH() + barH + 16);
    cat.style.setProperty('--stick', `${stick}px`);
    // Added to the page's scroll-padding when a link lands on a crate or a shelf below the bar.
    cat.style.setProperty('--bar-h', `${barH}px`);
  }
  // When the list changes under a reader who has scrolled into it, keep its top in view.
  function settleScroll() {
    const top = shelvesEl.getBoundingClientRect().top;
    const limit = wide.matches ? navH() : stick - 16;
    if (top < limit - 1) scrollTo({ top: Math.max(0, scrollY + top - stick + 4), behavior: 'instant' });
  }
  let stuck = false;
  function onScroll() {
    const s = !wide.matches && bar.getBoundingClientRect().top <= navH() + 0.5 && cat.getBoundingClientRect().bottom > stick;
    if (s !== stuck) bar.classList.toggle('stuck', (stuck = s));
  }

  /* ---------------------------------------------------------------- motion */
  let tilt = 1;
  function drop(el, delay) {
    const it = itemOf.get(el);
    if (it) {
      it.landed = true;
      el.classList.add('landed');
    }
    if (!moving) return;
    tilt = -tilt;
    const r = 1.6 * tilt;
    el.animate([
      { opacity: 0, transform: `translateY(-30px) rotate(${r}deg) scale(1.025)` },
      { opacity: 1, transform: `translateY(3px) rotate(${-r * 0.15}deg) scale(1.008, .982)`, offset: 0.6 },
      { opacity: 1, transform: 'translateY(-1px) rotate(0deg) scale(1)', offset: 0.82 },
      { opacity: 1, transform: 'none' },
    ], { duration: 660, delay, easing: 'cubic-bezier(.3,.7,.4,1)', fill: 'backwards' });
  }
  function ghost(el, f, base) {
    const g = el.cloneNode(true);
    g.removeAttribute('id');
    for (const n of g.querySelectorAll('[id]')) n.removeAttribute('id');
    g.classList.remove('off', 'hl');
    g.classList.add('ghost', 'landed');
    g.setAttribute('aria-hidden', 'true');
    g.inert = true;
    g.style.cssText = `left:${f.left - base.left}px;top:${f.top - base.top}px;width:${f.width}px;height:${f.height}px`;
    cat.append(g);
    const a = g.animate(
      [{ opacity: 1, transform: 'none' }, { opacity: 0, transform: 'translateY(-16px) scale(.95)' }],
      { duration: 200, easing: 'cubic-bezier(.5,0,.75,0)', fill: 'forwards' },
    );
    a.onfinish = a.oncancel = () => g.remove();
  }
  function tracked() {
    const els = [];
    for (const s of shelves) {
      if (s.el.classList.contains('off')) continue;
      els.push(s.head);
      if (!s.slot.classList.contains('off')) els.push(s.slot);
    }
    for (const it of items) if (it.on) els.push(it.el);
    return els;
  }

  /* render: compute the view from the state, apply it, and animate the difference */
  function render({ animate = true, scroll = true } = {}) {
    const flip = moving && animate;
    let first = null;
    if (flip) {
      first = new Map(tracked().map((el) => [el, el.getBoundingClientRect()]));
      for (const el of first.keys()) for (const a of el.getAnimations()) a.cancel();
      for (const g of $$(':scope > .ghost')) g.remove();
    }
    const info = compute();
    apply(info);
    if (scroll) settleScroll();
    if (!flip) return info;
    const vh = innerHeight;
    const near = (r) => r.bottom > -60 && r.top < vh + 60;
    const now = tracked();
    const nowSet = new Set(now);
    const entering = [];
    for (const el of now) {
      const r = el.getBoundingClientRect();
      const f = first.get(el);
      // A crate that was out of sight is set down rather than flown in across the others.
      if (f && near(f)) {
        const dx = f.left - r.left;
        const dy = f.top - r.top;
        if (Math.abs(dx) > 0.5 || Math.abs(dy) > 0.5) {
          el.animate([{ transform: `translate(${dx}px, ${dy}px)` }, { transform: 'none' }], { duration: 560, easing: EASE });
        }
      } else if (near(r)) entering.push(el);
    }
    entering.forEach((el, i) => drop(el, 70 + Math.min(i, 10) * 38));
    const base = cat.getBoundingClientRect();
    let n = 0;
    for (const [el, f] of first) {
      if (nowSet.has(el) || !near(f) || n++ > 30) continue;
      ghost(el, f, base);
    }
    return info;
  }

  /* ---------------------------------------------------------------- the address bar */
  let urlTimer = 0;
  const otherParams = () => {
    const p = new URLSearchParams(location.search);
    p.delete('q');
    p.delete('cat');
    const qs = p.toString();
    return qs ? `?${qs}` : '';
  };
  function writeURL() {
    clearTimeout(urlTimer);
    const p = new URLSearchParams(location.search);
    p.delete('q');
    p.delete('cat');
    if (state.q.trim()) p.set('q', state.q.trim());
    if (state.cat) p.set('cat', state.cat);
    const qs = p.toString();
    let hash = location.hash;
    if (/^#(lib|cat)-/.test(hash) || (qs && !hash)) hash = '#libraries';
    const url = location.pathname + (qs ? `?${qs}` : '') + hash;
    if (url !== location.pathname + location.search + location.hash) history.replaceState(history.state, '', url);
  }

  /* ---------------------------------------------------------------- actions */
  function clearHighlight() {
    for (const el of $$('.pkg.hl')) el.classList.remove('hl');
  }
  function onQuery() {
    state.q = input.value;
    clearHighlight();
    const info = render();
    speak(info, 600);
    clearTimeout(urlTimer);
    urlTimer = setTimeout(writeURL, 250);
  }
  function setCat(id) {
    state.cat = id;
    for (const s of shelves) s.open = false;
    clearHighlight();
    const info = render();
    speak(info, 150);
    writeURL();
  }
  let hlTimer = 0;
  // Make a crate visible: clear a search or category that hides it and open its shelf.
  function show(it) {
    if (it.on) return;
    if (!it.hit || (state.cat && state.cat !== it.shelf.id)) {
      state.q = '';
      state.cat = '';
      input.value = '';
    }
    it.shelf.open = true;
    speak(render({ animate: false, scroll: false }), 150);
    clearTimeout(urlTimer);
    history.replaceState(history.state, '', `${location.pathname}${otherParams()}#lib-${it.name}`);
  }
  function mark(it, smooth) {
    clearHighlight();
    if (!it.landed) drop(it.el, 0);
    it.el.classList.add('hl');
    clearTimeout(hlTimer);
    hlTimer = setTimeout(clearHighlight, 8000);
    if (moving) {
      it.el.animate([
        { transform: 'none' },
        { transform: 'translateY(-10px) rotate(-.6deg) scale(1.02)', offset: 0.35 },
        { transform: 'translateY(2px) scale(1.004, .99)', offset: 0.72 },
        { transform: 'none' },
      ], { duration: 760, delay: smooth ? 420 : 120, easing: 'cubic-bezier(.3,.7,.4,1)' });
    }
  }
  // For a #lib- or #cat- fragment: change the view so that its target shows. Returns the element
  // to scroll to, and a function that marks it once the scroll has begun.
  function prepare(id) {
    if (id.startsWith('lib-')) {
      const it = itemByName.get(id.slice(4));
      if (!it) return null;
      show(it);
      updateStick();
      return { el: it.el, after: (smooth) => mark(it, smooth) };
    }
    if (id.startsWith('cat-') && shelfById.has(id.slice(4))) {
      // A link to a shelf, as the chips are without the script: show that category.
      state.cat = id.slice(4);
      for (const s of shelves) s.open = false;
      clearHighlight();
      speak(render({ animate: false, scroll: false }), 150);
      writeURL();
      updateStick();
      return { el: cat, after: () => {} };
    }
    return null;
  }
  const land = (id, smooth) => {
    const K = window.Kamotsu;
    if (K && K.land) K.land(id, { smooth });
    else {
      const t = prepare(id);
      if (t) {
        t.el.scrollIntoView({ block: 'start', behavior: smooth && moving ? 'smooth' : 'instant' });
        t.after(smooth);
      }
    }
  };
  window.Kamotsu = Object.assign(window.Kamotsu || {}, { catalogue: { prepare } });

  async function copy(it) {
    const text = it.copy.dataset.dep;
    let ok = false;
    try {
      await navigator.clipboard.writeText(text);
      ok = true;
    } catch {
      const ta = make('textarea');
      ta.value = text;
      ta.setAttribute('readonly', '');
      ta.style.cssText = 'position:fixed;top:0;left:0;opacity:0;pointer-events:none';
      document.body.append(ta);
      ta.select();
      try { ok = document.execCommand('copy'); } catch { ok = false; }
      ta.remove();
      it.copy.focus({ preventScroll: true });
    }
    if (ok) {
      stamp(it, T.copy_done);
      say(T.copy_done_said);
      return;
    }
    setOpen(it, true);
    const code = $('code', it.more);
    let selected = false;
    try {
      getSelection().selectAllChildren(code);
      selected = getSelection().toString() === code.textContent;
    } catch { selected = false; }
    stamp(it, selected ? T.copy_selected : T.copy_failed);
    say(selected ? T.copy_selected_said : T.copy_failed_said);
  }
  function stamp(it, text) {
    const foot = it.copy.parentElement;
    for (const old of $$('.stamp', foot)) old.remove();
    const s = make('span', 'stamp');
    s.setAttribute('aria-hidden', 'true');
    s.append(make('b', null, text === T.copy_done ? '済' : '!'), text);
    if (text !== T.copy_done) s.classList.add('warn');
    foot.append(s);
    if (!moving) {
      setTimeout(() => s.remove(), 1600);
      return;
    }
    s.animate([
      { opacity: 0, transform: 'rotate(-18deg) scale(2.2)' },
      { opacity: 1, transform: 'rotate(-6deg) scale(.92)', offset: 0.55 },
      { opacity: 1, transform: 'rotate(-7deg) scale(1)' },
    ], { duration: 420, easing: 'cubic-bezier(.2,.9,.3,1)' });
    it.el.animate(
      [{ transform: 'none' }, { transform: 'translateY(2px) scale(1.003, .994)', offset: 0.35 }, { transform: 'none' }],
      { duration: 320, delay: 200, easing: 'ease-out' },
    );
    const out = s.animate([{ opacity: 1 }, { opacity: 0 }], { duration: 450, delay: 1400, fill: 'forwards' });
    out.onfinish = () => s.remove();
  }
  function setOpen(it, open) {
    if (!it.more || it.more.hidden === !open) return;
    it.more.hidden = !open;
    it.toggle.setAttribute('aria-expanded', String(open));
    it.toggle.classList.remove('hit');
    if (open && moving) {
      it.more.animate([{ opacity: 0, transform: 'translateY(-6px)' }, { opacity: 1, transform: 'none' }], { duration: 260, easing: EASE });
    }
  }

  /* ---------------------------------------------------------------- events */
  input.addEventListener('input', onQuery);
  input.addEventListener('keydown', (e) => {
    if (e.key === 'Escape') {
      if (input.value) {
        e.preventDefault();
        input.value = '';
        onQuery();
      } else if (state.cat) {
        e.preventDefault();
        setCat('');
      } else input.blur();
    } else if (e.key === 'Enter' && !e.isComposing) {
      const firstHit = items.find((it) => it.on);
      if (firstHit) {
        e.preventDefault();
        firstHit.link.focus();
      }
    }
  });
  group.addEventListener('click', (e) => {
    const b = e.target.closest('.chip');
    if (!b) return;
    setCat(b.dataset.cat && b.dataset.cat === state.cat ? '' : b.dataset.cat);
  });
  shelvesEl.addEventListener('click', (e) => {
    const el = e.target.closest('.pkg-copy, .pkg-toggle, .pkg-perma');
    if (!el) return;
    const it = itemOf.get(el.closest('.pkg'));
    if (!it) return;
    if (el.classList.contains('pkg-copy')) copy(it);
    else if (el.classList.contains('pkg-toggle')) setOpen(it, it.more.hidden);
    else {
      e.preventDefault();
      history.pushState(history.state, '', `${location.pathname}${location.search}#lib-${it.name}`);
      land(`lib-${it.name}`, true);
    }
  });
  // "/" searches the libraries while the catalogue is on screen; elsewhere ui.js gives it to the
  // quick-jump palette.
  document.addEventListener('keydown', (e) => {
    if (e.key !== '/' || e.ctrlKey || e.metaKey || e.altKey || e.defaultPrevented || e.isComposing) return;
    const t = e.target;
    if (t instanceof Element && t.closest('input, textarea, select, [contenteditable]:not([contenteditable="false"])')) return;
    const r = cat.getBoundingClientRect();
    if (r.top > innerHeight * 0.6 || r.bottom < innerHeight * 0.4) return;
    e.preventDefault();
    if (r.top > innerHeight * 0.4) scrollTo({ top: Math.max(0, scrollY + r.top - navH() - 20), behavior: 'instant' });
    input.focus({ preventScroll: true });
    input.select();
  });
  addEventListener('scroll', onScroll, { passive: true });
  let resizeTimer = 0;
  addEventListener('resize', () => {
    clearTimeout(resizeTimer);
    resizeTimer = setTimeout(() => {
      const was = keep;
      measureKeep();
      updateStick();
      if (keep !== was) render({ animate: false, scroll: false });
      onScroll();
    }, 120);
  });

  // The hint is the placeholder where it fits; in the narrow sidebar the label stands in for it.
  const pen = document.createElement('canvas').getContext('2d');
  function fitHint() {
    const cs = getComputedStyle(input);
    const room = input.clientWidth - parseFloat(cs.paddingLeft) - parseFloat(cs.paddingRight);
    if (!pen || room <= 0) return;
    pen.font = `${cs.fontWeight} ${cs.fontSize} ${cs.fontFamily}`;
    input.placeholder = pen.measureText(T.search_hint).width <= room ? T.search_hint : T.search_label;
  }
  addEventListener('resize', fitHint);
  if (document.fonts && document.fonts.ready) document.fonts.ready.then(fitHint);

  /* ---------------------------------------------------------------- start */
  fitHint();
  measureKeep();
  const info = render({ animate: false, scroll: false });
  speak(info, 0);
  updateStick();
  onScroll();
  // kamotsu.js prepares a #lib- or #cat- fragment on arrival and ui.js scrolls to it; without
  // kamotsu.js, land here.
  if (/^#(lib|cat)-/.test(location.hash)) {
    addEventListener('DOMContentLoaded', () => {
      if (!(window.Kamotsu && window.Kamotsu.land)) land(decodeURIComponent(location.hash.slice(1)), false);
    }, { once: true });
  } else if (state.q || state.cat) writeURL();

  // Crates are set down as they come into view. Only now may one start transparent.
  if (moving && 'IntersectionObserver' in window) {
    let queue = [];
    let frame = 0;
    const io = new IntersectionObserver((entries) => {
      for (const en of entries) {
        if (!en.isIntersecting) continue;
        io.unobserve(en.target);
        const it = itemOf.get(en.target);
        if (it && !it.landed) queue.push(it.el);
      }
      if (queue.length && !frame) {
        frame = requestAnimationFrame(() => {
          frame = 0;
          queue.sort((a, b) => (a.compareDocumentPosition(b) & Node.DOCUMENT_POSITION_FOLLOWING ? -1 : 1));
          queue.forEach((el, i) => drop(el, Math.min(i, 12) * 45));
          queue = [];
        });
      }
    }, { rootMargin: '0px 0px -6% 0px' });
    for (const it of items) if (!it.landed) io.observe(it.el);
    cat.classList.add('armed');
  }
})();
