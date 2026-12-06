/* The shared interface layer of makoto-lang.org and kamotsu.io, with ui.css.

   Both sites carry identical copies of this file and of ui.css. Edit one, then copy it to the
   other site's assets/ directory. Load it with `defer` before motion.js.

   Every page reads completely without it. This script only adds what needs a script:
   - syntax colouring for <pre><code class="language-makoto|rust|sh|toml|console">, where the
     contract words (requires, ensures, invariant, decreases, spec, example, …) stand out;
   - a copy button on every command and code block; in a terminal transcript it copies the
     commands only. Existing <button data-copy="id"> buttons copy the element with that id;
   - tabs: [data-tabs] around panels marked data-tab="Label", or around an existing
     [role=tablist]; a URL fragment naming a panel selects it;
   - heading anchors, an "on this page" scrollspy for .toc, the mobile menu (details.nav-menu)
     and pointer light on .ui-card;
   - on arrival at a URL fragment, the target is settled under the header once fonts and the
     scripts' controls have changed the layout;
   - an Expand all / Collapse all button above each .faq;
   - a quick-jump palette on "/" or Cmd/Ctrl-K over the page's sections and the site map in the
     header and footer. It needs no network. Its button's <kbd> shows ⌘K on Apple platforms and
     Ctrl+K elsewhere.
   Copy buttons say what they copy (data-copy-kind="command|commands|code", or the words of an
   existing label) and announce the result in a status region. A floating rail (.toc-float)
   takes .on-dark over dark bands.
   Nothing starts hidden before this script runs, so nothing stays hidden if it fails. */
(() => {
  'use strict';
  const root = document.documentElement;
  const $ = (s, r = document) => r.querySelector(s);
  const $$ = (s, r = document) => [...r.querySelectorAll(s)];
  const make = (tag, cls, text) => {
    const e = document.createElement(tag);
    if (cls) e.className = cls;
    if (text != null) e.textContent = text;
    return e;
  };
  const safe = (name, f) => {
    try {
      f();
    } catch (err) {
      console.error(`ui.js: ${name}`, err);
    }
  };
  const fine = matchMedia('(hover: hover) and (pointer: fine)');
  const still = matchMedia('(prefers-reduced-motion: reduce)');
  // Apple platforms show ⌘K; userAgentData reports "macOS", navigator.platform "MacIntel".
  const mac = /mac|iphone|ipad|ipod/i.test(navigator.userAgentData?.platform || navigator.platform || navigator.userAgent || '');
  let uid = 0;
  root.classList.add('ui');

  const live = make('span', 'ui-sr');
  live.setAttribute('role', 'status');
  document.body.append(live);
  const say = (text) => {
    live.textContent = '';
    setTimeout(() => { live.textContent = text; }, 40);
  };

  /* ------------------------------------------------------------------ syntax colouring */
  const esc = (s) => s.replace(/[&<>]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;' })[c]);
  const tok = (cls, s) => `<span class="${cls}">${esc(s)}</span>`;
  const set = (s) => new Set(s.split(' '));
  // Reserved words of kotowari/01-language.md §1; the contract and proof words stand out.
  const KEYWORDS = set('as assert assume axiom by const decreases else ensures enum example exists false fn forall ghost if in invariant lemma let match mod mut old proof pub requires result return self spec struct true type unreachable use uses where while');
  const CONTRACT = set('requires ensures invariant decreases spec example lemma axiom proof assert assume forall exists old result ghost by uses');
  const TYPES = set('bool i8 i16 i32 i64 u8 u16 u32 u64 usize int nat Option Seq Some None');
  const CLAUSE = /^\s*(requires|ensures|invariant|decreases)\b/;
  const MK = /(\/\/.*)|(\/\*)|(b?"(?:\\.|[^"\\])*")|(\b(?:0x[0-9A-Fa-f_]+|0o[0-7_]+|0b[01_]+|\d[\d_]*)(?:[iu](?:8|16|32|64|size))?\b)|(<==>|==>|\bas%|[+\-*]%|<<%)|([A-Za-z_]\w*)(?=(\s*\()?)/g;

  function makoto(src, clauses = true) {
    let block = false;
    return src.split('\n').map((line) => {
      let out = '';
      let at = 0;
      if (block) {
        const e = line.indexOf('*/');
        if (e < 0) return tok('hl-c', line);
        out += tok('hl-c', line.slice(0, e + 2));
        at = e + 2;
        block = false;
      }
      MK.lastIndex = at;
      for (let m; (m = MK.exec(line));) {
        out += esc(line.slice(at, m.index));
        at = MK.lastIndex;
        if (m[1]) out += tok(m[1].startsWith('///') ? 'hl-c hl-doc' : 'hl-c', m[1]);
        else if (m[2]) {
          const e = line.indexOf('*/', m.index + 2);
          if (e < 0) {
            out += tok('hl-c', line.slice(m.index));
            block = true;
            at = line.length;
            break;
          }
          out += tok('hl-c', line.slice(m.index, e + 2));
          at = MK.lastIndex = e + 2;
        } else if (m[3]) out += tok('hl-str', m[3]);
        else if (m[4]) out += tok('hl-n', m[4]);
        else if (m[5]) out += tok(m[5].includes('%') ? 'hl-o' : 'hl-s', m[5]);
        else if (m[6]) {
          const w = m[6];
          const cls = CONTRACT.has(w) ? 'hl-s' : KEYWORDS.has(w) ? 'hl-k'
            : TYPES.has(w) || /^[A-Z]/.test(w) ? 'hl-t' : m[7] ? 'hl-f' : '';
          out += cls ? tok(cls, w) : esc(w);
        }
      }
      out += esc(line.slice(at));
      return clauses && CLAUSE.test(line) ? `<span class="hl-clause">${out}</span>` : out;
    }).join('\n');
  }

  // One shell command line: the command word, flags, strings, operators and comments.
  function shLine(line) {
    let out = '';
    let cmd = true;
    const re = /(\s+)|('[^']*'|"(?:\\.|[^"\\])*")|(#.*$)|(\|\||\||&&|;)|([^\s'"|;&]+)/g;
    for (let m; (m = re.exec(line));) {
      if (m[1]) out += m[1];
      else if (m[2]) out += tok('hl-str', m[2]);
      else if (m[3]) out += tok('hl-c', m[3]);
      else if (m[4]) {
        out += tok('hl-o', m[4]);
        cmd = true;
      } else {
        const w = m[5];
        if (cmd && /^[A-Za-z_]\w*=/.test(w)) out += tok('hl-t', w);
        else if (cmd) {
          out += tok('hl-f', w);
          cmd = false;
        } else out += /^--?[A-Za-z]/.test(w) ? tok('hl-k', w) : esc(w);
      }
    }
    return out;
  }
  const sh = (src) => src.split('\n').map((l) => (/^\s*#/.test(l) ? tok('hl-c', l) : shLine(l))).join('\n');

  const tomlValue = (s) => {
    let out = '';
    const re = /("(?:\\.|[^"\\])*"|'[^']*')|(\b(?:true|false)\b)|(-?\b\d[\d_.:+-]*\b)|(#.*$)|([A-Za-z_][\w-]*)(?=\s*=)/g;
    let at = 0;
    for (let m; (m = re.exec(s));) {
      out += esc(s.slice(at, m.index));
      at = re.lastIndex;
      out += m[1] ? tok('hl-str', m[1]) : m[2] || m[3] ? tok('hl-n', m[2] || m[3]) : m[4] ? tok('hl-c', m[4]) : tok('hl-t', m[5]);
    }
    return out + esc(s.slice(at));
  };
  const toml = (src) => src.split('\n').map((line) => {
    let m;
    if (/^\s*#/.test(line)) return tok('hl-c', line);
    if ((m = /^(\s*)(\[\[?[^\]]+\]\]?)(.*)$/.exec(line))) return m[1] + tok('hl-k', m[2]) + tomlValue(m[3]);
    if ((m = /^(\s*)([\w."-]+)(\s*=\s*)(.*)$/.exec(line))) return m[1] + tok('hl-t', m[2]) + esc(m[3]) + tomlValue(m[4]);
    return tomlValue(line);
  }).join('\n');

  // A terminal transcript: prompts and commands, tool status words, errors, acceptance.
  const okText = (s) => esc(s).replace(/(check passed.*|accepted all .*|accepted: .*|: \d+ accepted.*|byte for byte.*)$/, '<span class="hl-ok">$1</span>');
  const transcript = (src) => src.split('\n').map((line) => {
    let m;
    if ((m = /^(\s*)([$%]) (.*)$/.exec(line))) return m[1] + tok('hl-p', m[2]) + ' ' + shLine(m[3]);
    if (/^\s*#/.test(line)) return tok('hl-c', line);
    if ((m = /^(error(?:\[\w+\])?:)(.*)$/.exec(line))) return tok('hl-err', m[1]) + esc(m[2]);
    if ((m = /^(warning(?:\[\w+\])?:)(.*)$/.exec(line))) return tok('hl-warn', m[1]) + esc(m[2]);
    if ((m = /^(\s*\d+\s*\|)(.*)$/.exec(line))) return tok('hl-c', m[1]) + makoto(m[2], false);
    if (/^\s*(-->|\||= )/.test(line)) return tok('hl-c', line);
    if ((m = /^(\s{0,12})([A-Za-z][A-Za-z0-9]*)(  .*)$/.exec(line))) return m[1] + tok('hl-st', m[2]) + okText(m[3]);
    return okText(line);
  }).join('\n');

  const mkt = (s) => makoto(s);
  // Rust shares enough of Makoto's syntax for the same colouring, without the contract bars.
  const LANGS = { makoto: mkt, mkt, rust: (s) => makoto(s, false), sh, shell: sh, bash: sh, toml, console: transcript, terminal: transcript };
  safe('highlight', () => {
    for (const code of $$('pre code[class*="language-"]')) {
      if (code.children.length || code.dataset.hl === 'off') continue;
      const lang = (/language-(\w+)/.exec(code.className) || [])[1];
      if (!LANGS[lang]) continue;
      code.innerHTML = LANGS[lang](code.textContent);
      code.classList.add('hl');
    }
  });

  /* ------------------------------------------------------------------ copy */
  // The commands of a transcript: what follows each prompt, with its continuation lines.
  const commands = (text) => {
    const out = [];
    let more = false;
    for (const line of text.split('\n')) {
      const m = /^\s*[$%] (.*)$/.exec(line);
      if (m) {
        if (out[out.length - 1] !== m[1]) out.push(m[1]);
        more = /\\$/.test(m[1]);
      } else if (more) {
        out.push(line);
        more = /\\$/.test(line);
      }
    }
    return out.length ? out.join('\n') : text;
  };
  const sealMark = () => {
    const i = make('i', 'ui-seal', '済');
    i.setAttribute('aria-hidden', 'true');
    return i;
  };
  // What a button copies decides its words: [idle label, copied, selected, failed]. The labels
  // after a click are Copied, Selected and Couldn’t copy.
  const COPY = {
    command: ['Copy command', 'Command copied to clipboard.', 'The command is selected. Copy it to your clipboard.', 'Select the command and copy it manually.'],
    commands: ['Copy commands', 'Commands copied to clipboard.', 'The commands are selected. Copy them to your clipboard.', 'Select the commands and copy them manually.'],
    code: ['Copy code', 'Code copied to clipboard.', 'The code is selected. Copy it to your clipboard.', 'Select the code and copy it manually.'],
  };
  // data-copy-kind="command|commands|code" names it; otherwise the button's own words do.
  const kindOf = (button, fallback) => {
    if (COPY[button.dataset.copyKind]) return button.dataset.copyKind;
    const words = `${button.textContent} ${button.getAttribute('aria-label') || ''}`;
    return /\bcommands\b/i.test(words) ? 'commands' : /\bcommand\b/i.test(words) ? 'command' : fallback || 'code';
  };
  const wire = (button, text, source, kind) => {
    kind = kindOf(button, kind);
    const words = COPY[kind];
    let label = $('.ui-copy-t', button);
    if (!label) {
      const own = button.textContent.trim();
      button.textContent = '';
      label = make('span', 'ui-copy-t', own || words[0]);
      button.append(label);
    }
    const idle = label.textContent;
    if (!$('.ui-seal', button)) button.append(sealMark());
    button.classList.add('ui-copy');
    button.hidden = false;
    let restore = 0;
    button.addEventListener('click', async () => {
      clearTimeout(restore);
      button.classList.remove('done', 'sel', 'fail');
      try {
        await navigator.clipboard.writeText(text());
        void button.offsetWidth;
        button.classList.add('done');
        label.textContent = 'Copied';
        say(words[1]);
      } catch {
        let selected = false;
        try {
          const el = source();
          if (el) {
            const range = document.createRange();
            range.selectNodeContents(el);
            const sel = getSelection();
            sel.removeAllRanges();
            sel.addRange(range);
            selected = !sel.isCollapsed;
          }
        } catch {
          selected = false;
        }
        button.classList.add(selected ? 'sel' : 'fail');
        label.textContent = selected ? 'Selected' : 'Couldn’t copy';
        say(words[selected ? 2 : 3]);
      }
      restore = setTimeout(() => {
        button.classList.remove('done', 'sel', 'fail');
        label.textContent = idle;
      }, 2400);
    });
  };
  const copyButton = (kind, text, source, label) => {
    const b = make('button');
    b.type = 'button';
    b.dataset.copyKind = kind;
    if (label) b.textContent = label;
    wire(b, text, source, kind);
    return b;
  };

  safe('copy', () => {
    for (const b of $$('button[data-copy]')) {
      const src = document.getElementById(b.dataset.copy);
      if (src) wire(b, () => src.textContent.replace(/\n+$/, ''), () => src);
    }
    const editors = new Set();
    for (const pre of $$('pre')) {
      if (pre.closest('[data-nocopy], .command, .shell, .xp-stage, .hero')) continue;
      const code = $('code', pre);
      const term = pre.closest('.term');
      const isLog = !!term || (code && /language-(console|terminal)/.test(code.className));
      const snap = pre.textContent.replace(/\n+$/, ''); // before motion.js retypes a transcript
      const text = () => (isLog ? commands(snap) : snap);
      // A transcript copies its commands; a shell block is commands too; anything else is code.
      const isSh = code && /language-(sh|shell|bash)\b/.test(code.className);
      const n = isLog ? (snap.match(/^\s*[$%] /gm) || []).length : isSh ? snap.split('\n').filter((l) => l.trim() && !/^\s*#/.test(l)).length : 0;
      const kind = isLog || isSh ? (n > 1 ? 'commands' : 'command') : 'code';
      // data-copy-label on the <pre> or its .term supplies the button's words
      const label = pre.dataset.copyLabel || term?.dataset.copyLabel || '';
      const editor = pre.closest('.editor');
      if (editor) {
        if (editors.has(editor)) continue;
        editors.add(editor);
        const shown = () => $$('pre', editor).find((p) => !p.hidden) || pre;
        const bar = $('.tabs', editor);
        if (bar) bar.append(copyButton('code', () => shown().textContent.replace(/\n+$/, ''), shown));
        continue;
      }
      const bar = term ? $('.bar', term) : pre.previousElementSibling?.matches('.code-bar') ? pre.previousElementSibling : null;
      if (bar) {
        bar.append(copyButton(kind, text, () => pre, label));
        continue;
      }
      const box = make('div', 'ui-pre');
      pre.before(box);
      box.append(pre, copyButton(kind, text, () => pre, label));
    }
  });

  /* ------------------------------------------------------------------ tabs */
  const panels = new Map(); // panel id -> select()
  safe('tabs', () => {
    for (const box of $$('[data-tabs]')) {
      let tabs = $$('[role=tab]', box);
      let list = $('[role=tablist]', box);
      let ink = null;
      if (!tabs.length) {
        const ps = $$(':scope > [data-tab]', box);
        if (ps.length < 2) continue;
        list = make('div', 'ui-tablist');
        list.setAttribute('role', 'tablist');
        if (box.dataset.tabs) list.setAttribute('aria-label', box.dataset.tabs);
        tabs = ps.map((p) => {
          if (!p.id) p.id = `ui-panel-${++uid}`;
          const t = make('button', 'ui-tab', p.dataset.tab);
          t.type = 'button';
          t.id = `${p.id}-tab`;
          t.setAttribute('role', 'tab');
          t.setAttribute('aria-controls', p.id);
          p.setAttribute('role', 'tabpanel');
          p.setAttribute('aria-labelledby', t.id);
          p.tabIndex = 0;
          list.append(t);
          return t;
        });
        ink = make('i', 'ui-tab-ink');
        ink.setAttribute('aria-hidden', 'true');
        list.append(ink);
        box.prepend(list);
        box.classList.add('ui-tabbed');
      }
      const ps = tabs.map((t) => document.getElementById(t.getAttribute('aria-controls')));
      const place = () => {
        // A tab list laid out as a column is vertical: Up and Down move between its tabs.
        if (getComputedStyle(list).flexDirection.startsWith('column')) list.setAttribute('aria-orientation', 'vertical');
        else list.removeAttribute('aria-orientation');
        const t = tabs.find((x) => x.getAttribute('aria-selected') === 'true');
        if (!ink || !t) return;
        ink.style.setProperty('--x', `${t.offsetLeft}px`);
        ink.style.setProperty('--w', t.offsetWidth);
      };
      const select = (k, focus) => {
        tabs.forEach((t, j) => {
          const on = j === k;
          t.setAttribute('aria-selected', String(on));
          t.tabIndex = on ? 0 : -1;
          if (ps[j]) ps[j].hidden = !on;
        });
        if (focus) tabs[k].focus();
        if (focus && list.scrollWidth > list.clientWidth) tabs[k].scrollIntoView({ block: 'nearest', inline: 'nearest' });
        place();
        box.dispatchEvent(new CustomEvent('ui:tab', { detail: { index: k, panel: ps[k] } }));
      };
      tabs.forEach((t, k) => {
        t.addEventListener('click', () => select(k));
        t.addEventListener('keydown', (e) => {
          const n = tabs.length;
          const keys = list.getAttribute('aria-orientation') === 'vertical'
            ? { ArrowDown: k + 1, ArrowUp: k - 1 + n } : { ArrowRight: k + 1, ArrowLeft: k - 1 + n };
          const to = { ...keys, Home: 0, End: n - 1 }[e.key];
          if (to == null) return;
          e.preventDefault();
          select(to % n, true);
        });
        if (ps[k]) panels.set(ps[k].id, () => select(k));
      });
      const fromHash = ps.findIndex((p) => p && `#${p.id}` === location.hash);
      const marked = tabs.findIndex((t) => t.getAttribute('aria-selected') === 'true');
      select(fromHash >= 0 ? fromHash : Math.max(0, marked));
      if (ink) {
        new ResizeObserver(place).observe(list);
        if (document.fonts) document.fonts.ready.then(place);
      }
    }
  });

  /* ------------------------------------------------------------------ fragments
     A fragment can name a tab panel or something inside a closed <details>: reveal it. */
  const reveal = (hash) => {
    const raw = hash.slice(1);
    if (!raw) return;
    let id = raw;
    try {
      id = decodeURIComponent(raw);
    } catch {
      // A malformed percent escape can still be part of a literal ID.
    }
    const el = document.getElementById(id);
    if (!el) return;
    if (panels.has(id)) panels.get(id)();
    for (let d = el.closest('details'); d; d = d.parentElement.closest('details')) d.open = true;
    return el;
  };
  safe('fragments', () => {
    addEventListener('hashchange', () => reveal(location.hash));
    const arrival = location.href;
    const el = reveal(location.hash);
    const navigation = performance.getEntriesByType('navigation')[0];
    if (!el || (navigation && navigation.type !== 'navigate')) return;
    // Arriving at a fragment: web fonts and the controls the scripts add can move the target
    // after the browser has scrolled to it, and an entrance animation can make the browser
    // aim at a moving box. Settle it after load using layout offsets, which ignore transforms.
    // Cancel when a reader interacts or navigates, leaving scroll restoration to the browser.
    const pending = new AbortController();
    const stop = () => pending.abort();
    for (const t of ['wheel', 'touchstart', 'keydown', 'pointerdown', 'hashchange', 'popstate', 'pagehide']) {
      addEventListener(t, stop, { signal: pending.signal, passive: true });
    }
    const loaded = new Promise((r) => (document.readyState === 'complete' ? r() : addEventListener('load', r, { once: true })));
    Promise.all([loaded, document.fonts ? document.fonts.ready : null]).then(() => requestAnimationFrame(() => {
      if (pending.signal.aborted) return;
      stop();
      if (location.href !== arrival || !el.offsetParent) return;
      let y = 0;
      for (let n = el; n; n = n.offsetParent) y += n.offsetTop;
      const pad = parseFloat(getComputedStyle(document.documentElement).scrollPaddingTop) || 0;
      const margin = parseFloat(getComputedStyle(el).scrollMarginTop) || 0;
      scrollTo({ top: Math.max(0, y - pad - margin), behavior: 'instant' });
    }));
  });

  /* ------------------------------------------------------------------ heading anchors */
  const sectionId = (h) => {
    if (h.id) return h.id;
    const sec = h.closest('section[id]');
    return sec && $('h2', sec) === h ? sec.id : '';
  };
  const headingText = (h) => [...h.childNodes].filter((n) => !(n.nodeType === 1 && n.matches('.ui-anchor'))).map((n) => n.textContent).join('').replace(/\s+/g, ' ').trim();
  safe('anchors', () => {
    for (const h of $$('main h2, main h3[id]')) {
      if (h.closest('.hero, .xp-stage, summary, [data-noanchor]') || h.classList.contains('ui-sr') || h.classList.contains('visually-hidden')) continue;
      const id = sectionId(h);
      if (!id) continue;
      // Hidden from the accessibility tree so it stays out of the section's name; the
      // palette and the "on this page" links reach the same places by keyboard.
      const a = make('a', 'ui-anchor', '#');
      a.href = `#${id}`;
      a.tabIndex = -1;
      a.setAttribute('aria-hidden', 'true');
      a.addEventListener('click', () => {
        const url = new URL(`#${id}`, location.href).href;
        if (navigator.clipboard) navigator.clipboard.writeText(url).then(() => say('Link copied.'), () => {});
      });
      h.append(a);
    }
  });

  /* ------------------------------------------------------------------ on this page */
  safe('toc', () => {
    for (const toc of $$('.toc')) {
      const map = new Map();
      for (const a of $$('a[href^="#"]', toc)) {
        const t = document.getElementById(decodeURIComponent(a.hash.slice(1)));
        if (t) map.set(t, a);
      }
      if (!map.size) continue;
      const seen = new Set();
      let cur = null;
      const io = new IntersectionObserver((entries) => {
        for (const e of entries) {
          if (e.isIntersecting) seen.add(e.target);
          else seen.delete(e.target);
        }
        const t = [...map.keys()].find((k) => seen.has(k));
        const a = t ? map.get(t) : null;
        if (!a || a === cur) return;
        if (cur) cur.removeAttribute('aria-current');
        cur = a;
        a.setAttribute('aria-current', 'location');
        if (toc.scrollHeight > toc.clientHeight + 4 || toc.scrollWidth > toc.clientWidth + 4) {
          const r = a.getBoundingClientRect();
          const b = toc.getBoundingClientRect();
          if (r.top < b.top || r.bottom > b.bottom) toc.scrollTop += r.top - b.top - b.height / 3;
        }
      }, { rootMargin: '-42% 0px -52% 0px' });
      for (const t of map.keys()) io.observe(t);
      // A floating rail waits until its page has scrolled past the element it names, and takes
      // its dark colours (.on-dark) over a dark band, the hero or the footer.
      const after = toc.dataset.after && $(toc.dataset.after);
      if (after) {
        new IntersectionObserver(([e]) => toc.classList.toggle('on', !e.isIntersecting && e.boundingClientRect.top < 0)).observe(after);
      } else toc.classList.add('on');
      if (toc.classList.contains('toc-float')) {
        let queued = 0;
        const shade = () => {
          queued = 0;
          const r = toc.getBoundingClientRect();
          if (!r.width) return;
          const under = document.elementsFromPoint(r.left + r.width / 2, r.top + r.height / 2).find((e) => !toc.contains(e));
          toc.classList.toggle('on-dark', !!(under && under.closest('.dark, .foot, .hero, [data-dark]')));
        };
        const ask = () => {
          if (!queued) queued = requestAnimationFrame(shade);
        };
        addEventListener('scroll', ask, { passive: true });
        addEventListener('resize', ask, { passive: true });
        ask();
      }
    }
  });

  /* ------------------------------------------------------------------ question lists
     A .faq of two or more <details> gets one button that opens or closes every answer. */
  safe('faq', () => {
    for (const faq of $$('.faq')) {
      const items = $$(':scope > details', faq);
      if (items.length < 2) continue;
      const b = make('button', 'ui-faq-all');
      b.type = 'button';
      const sync = () => {
        b.textContent = items.every((d) => d.open) ? 'Collapse all' : 'Expand all';
      };
      b.addEventListener('click', () => {
        const open = !items.every((d) => d.open);
        for (const d of items) d.open = open;
        sync();
      });
      for (const d of items) d.addEventListener('toggle', sync);
      const bar = make('div', 'ui-faq-tools');
      bar.append(b);
      faq.before(bar);
      sync();
    }
  });

  /* ------------------------------------------------------------------ mobile menu */
  safe('menu', () => {
    for (const d of $$('details.nav-menu')) {
      const close = (focus) => {
        if (!d.open) return;
        d.open = false;
        if (focus) $('summary', d).focus();
      };
      d.addEventListener('click', (e) => {
        if (e.target.closest('a')) close(false);
      });
      addEventListener('keydown', (e) => {
        if (e.key === 'Escape') close(true);
      });
      document.addEventListener('pointerdown', (e) => {
        if (!d.contains(e.target)) close(false);
      });
      addEventListener('resize', () => {
        if (getComputedStyle($('summary', d)).display === 'none') close(false);
      }, { passive: true });
    }
  });

  /* ------------------------------------------------------------------ pointer light */
  safe('cards', () => {
    if (!fine.matches || still.matches) return;
    for (const card of $$('.ui-card')) {
      let ev = null;
      let queued = 0;
      card.addEventListener('pointermove', (e) => {
        ev = e;
        if (queued) return;
        queued = requestAnimationFrame(() => {
          queued = 0;
          const r = card.getBoundingClientRect();
          card.style.setProperty('--mx', `${(ev.clientX - r.left).toFixed(0)}px`);
          card.style.setProperty('--my', `${(ev.clientY - r.top).toFixed(0)}px`);
        });
      }, { passive: true });
    }
  });

  /* ------------------------------------------------------------------ quick jump
     The index is the page's own sections and the links of the header, the "on this page"
     rail and the footer site map, so it matches the page and needs no network. */
  const palette = (() => {
    let dlg = null;
    let input = null;
    let list = null;
    let items = [];
    let found = [];
    let at = 0;
    const clean = (s) => s.replace(/\s+/g, ' ').replace(/\s*[↗→↓#]+\s*$/, '').trim();
    const index = () => {
      const out = [];
      const seen = new Set();
      const add = (href, title, group) => {
        if (!href || !title) return;
        let url;
        try {
          url = new URL(href, location.href);
        } catch {
          return;
        }
        if (!/^https?:$/.test(url.protocol)) return;
        const key = url.href.replace(/\/(#|$)/, '$1');
        if (seen.has(key)) return;
        seen.add(key);
        out.push({ url, title, group, ext: url.origin !== location.origin });
      };
      const here = 'On this page';
      for (const a of $$('.toc a[href^="#"]')) add(a.getAttribute('href'), clean(a.textContent), here);
      for (const h of $$('main h2, main h3[id]')) {
        if (h.closest('.xp-stage, [data-noanchor]')) continue;
        const id = sectionId(h);
        if (id) add(`#${id}`, clean(headingText(h)), here);
      }
      for (const a of $$('.nav-links a, .foot a[href]:not([href="#top"])')) {
        const col = a.closest('.foot-col');
        const h = col && $('.foot-h', col);
        add(a.getAttribute('href'), clean(a.textContent), h ? clean(h.textContent) : 'Site');
      }
      return out;
    };
    const score = (it, q) => {
      if (!q) return 1;
      const t = it.title.toLowerCase();
      const i = t.indexOf(q);
      if (i === 0) return 100 - t.length / 100;
      if (i > 0) return (/[\s\-–—:(/]/.test(t[i - 1]) ? 80 : 60) - i / 100;
      const g = `${it.group} ${it.url.pathname} ${it.url.hash}`.toLowerCase();
      if (g.includes(q)) return 30;
      let k = 0;
      for (const c of t) if (c === q[k]) k++;
      return k === q.length ? 10 - t.length / 100 : 0;
    };
    const mark = (title, q) => {
      const i = q ? title.toLowerCase().indexOf(q) : -1;
      if (i < 0) return esc(title);
      return `${esc(title.slice(0, i))}<mark>${esc(title.slice(i, i + q.length))}</mark>${esc(title.slice(i + q.length))}`;
    };
    const render = () => {
      const q = input.value.trim().toLowerCase();
      found = items.map((it) => [score(it, q), it]).filter(([s]) => s > 0).sort((a, b) => b[0] - a[0]).slice(0, 14).map(([, it]) => it);
      at = 0;
      list.replaceChildren(...found.map((it, k) => {
        const li = make('li', 'kbar-o');
        li.id = `kbar-o-${k}`;
        li.setAttribute('role', 'option');
        const a = make('a');
        a.href = it.url.href;
        a.tabIndex = -1;
        a.innerHTML = `<span class="kbar-t">${mark(it.title, q)}</span><span class="kbar-g">${esc(it.group)}${it.ext ? ` · ${esc(it.url.host)}` : ''}</span>`;
        li.append(a);
        li.addEventListener('pointermove', () => move(k, false));
        return li;
      }));
      if (!found.length) {
        const li = make('li', 'kbar-none', 'No matches. Try another word.');
        list.append(li);
      }
      move(0, false);
    };
    const move = (k, scroll = true) => {
      if (!found.length) {
        input.removeAttribute('aria-activedescendant');
        return;
      }
      at = (k + found.length) % found.length;
      $$('.kbar-o', list).forEach((li, j) => li.setAttribute('aria-selected', String(j === at)));
      input.setAttribute('aria-activedescendant', `kbar-o-${at}`);
      if (scroll) $(`#kbar-o-${at}`, list)?.scrollIntoView({ block: 'nearest' });
    };
    const go = (it) => {
      if (!it) return;
      dlg.close();
      if (it.url.origin === location.origin && it.url.pathname === location.pathname && it.url.hash) {
        location.hash = it.url.hash;
        reveal(it.url.hash);
      } else location.href = it.url.href;
    };
    const build = () => {
      dlg = make('dialog', 'kbar');
      dlg.setAttribute('aria-label', 'Jump to…');
      dlg.innerHTML = '<div class="kbar-box"><label class="kbar-in"><span class="ui-sr">Find a page or section</span>'
        + '<svg viewBox="0 0 20 20" aria-hidden="true"><circle cx="8.5" cy="8.5" r="5.5"/><path d="m13 13 4.5 4.5"/></svg>'
        + '<input type="text" role="combobox" aria-expanded="true" aria-controls="kbar-list" aria-autocomplete="list" autocomplete="off" spellcheck="false" placeholder="Find a page or section">'
        + '</label><ul id="kbar-list" class="kbar-list" role="listbox" aria-label="On this page · Site"></ul>'
        + '<p class="kbar-foot">Up or Down to choose · Enter to open · Esc to close</p></div>';
      document.body.append(dlg);
      input = $('input', dlg);
      list = $('ul', dlg);
      input.addEventListener('input', render);
      input.addEventListener('keydown', (e) => {
        if (e.key === 'ArrowDown') move(at + 1);
        else if (e.key === 'ArrowUp') move(at - 1);
        else if (e.key === 'Enter') go(found[at]);
        else return;
        e.preventDefault();
      });
      list.addEventListener('click', (e) => {
        const li = e.target.closest('.kbar-o');
        if (!li) return;
        e.preventDefault();
        go(found[$$('.kbar-o', list).indexOf(li)]);
      });
      dlg.addEventListener('click', (e) => {
        if (e.target === dlg) dlg.close();
      });
    };
    return {
      open() {
        if (!dlg) build();
        if (dlg.open) return;
        items = index();
        input.value = '';
        render();
        dlg.showModal();
        input.focus();
      },
    };
  })();
  safe('palette', () => {
    for (const b of $$('[data-palette-open]')) {
      b.hidden = false;
      const k = $('kbd', b);
      if (k) k.textContent = mac ? '⌘K' : 'Ctrl+K';
      b.setAttribute('aria-keyshortcuts', mac ? 'Meta+K' : 'Control+K');
      b.addEventListener('click', () => palette.open());
    }
    addEventListener('keydown', (e) => {
      if (e.defaultPrevented || e.isComposing) return;
      const typing = e.target.closest && e.target.closest('input, textarea, select, [contenteditable=""], [contenteditable=true]');
      if ((e.key === 'k' || e.key === 'K') && (e.metaKey || e.ctrlKey) && !e.altKey) {
        e.preventDefault();
        palette.open();
      } else if (e.key === '/' && !typing && !e.metaKey && !e.ctrlKey && !e.altKey) {
        e.preventDefault();
        palette.open();
      }
    });
  });
})();
