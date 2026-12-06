#!/usr/bin/env python3
"""Checks the static pages of makoto-lang.org and kamotsu.io. Standard library only.

Run from anywhere:

    python3 site/tests/test_pages.py                       # both sites
    python3 site/tests/test_pages.py --site makoto-lang.org  # one site
    python3 -m unittest discover -s site/tests -p test_pages.py

For every HTML page outside dist/ it checks: one <h1>; a title of at most 60 characters; a
meta description of 50 to 160 characters; a canonical URL on the page's own host and path; the
Open Graph and Twitter tags; parseable JSON-LD; no duplicate ids; that every internal link,
including links between the two sites, names an existing file and an existing #fragment; that
every <img> has alt text and intrinsic dimensions; and that GitHub links to the master branch
name files that exist in this checkout. Per site it checks that sitemap.xml lists exactly the
indexable pages and that robots.txt names it, and across sites that the shared motion.* and
ui.* assets are byte-identical. A page with a visible question list (.faq details) must carry
FAQPage JSON-LD with the same questions and answers. Pages marked noindex skip the search
checks. No page may keep a data-draft marker. Where a site's vercel.json sends a
Content-Security-Policy, every inline script on its pages must be allowed by its SHA-256 hash.
The makoto-lang.org home page must keep the fragment ids that other pages and old links use.

    python3 site/tests/test_pages.py --sync-faq site/makoto-lang.org/index.html

rewrites a page's FAQPage JSON-LD (or its <!--FAQ_LD--> placeholder) from its visible questions.
"""
import base64
import hashlib
import json
import os
import pathlib
import re
import sys
import unittest
import urllib.parse
import xml.etree.ElementTree as ET
from html.parser import HTMLParser

SITE_DIR = pathlib.Path(__file__).resolve().parent.parent
REPO = SITE_DIR.parent
SITES = {"makoto-lang.org": "https://makoto-lang.org", "kamotsu.io": "https://kamotsu.io"}
HOSTS = {"makoto-lang.org": "makoto-lang.org", "www.makoto-lang.org": "makoto-lang.org",
         "kamotsu.io": "kamotsu.io", "www.kamotsu.io": "kamotsu.io"}
SHARED = ["motion.css", "motion.js", "ui.css", "ui.js"]
GITHUB = re.compile(r"^https://github\.com/soramitsu/makoto/(blob|tree)/master(?:/([^?#]*))?")
VOID = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "source", "track", "wbr"}
ONLY = os.environ.get("PAGES_SITE", "")


# ------------------------------------------------------------------ a small DOM
class Node:
    __slots__ = ("tag", "attrs", "children", "parent", "line")

    def __init__(self, tag, attrs=None, parent=None, line=0):
        self.tag = tag
        self.attrs = dict(attrs or [])
        self.children = []
        self.parent = parent
        self.line = line

    def walk(self):
        for c in self.children:
            if isinstance(c, Node):
                yield c
                yield from c.walk()

    def classes(self):
        return (self.attrs.get("class") or "").split()

    def text(self):
        out = []

        def rec(n):
            for c in n.children:
                if isinstance(c, str):
                    out.append(c)
                elif c.tag not in ("script", "style", "template"):
                    rec(c)
        rec(self)
        return re.sub(r"\s+", " ", "".join(out)).strip()

    def raw(self):
        return "".join(c for c in self.children if isinstance(c, str))


class Builder(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.root = Node("#document")
        self.cur = self.root

    def handle_starttag(self, tag, attrs):
        n = Node(tag, attrs, self.cur, self.getpos()[0])
        self.cur.children.append(n)
        if tag not in VOID:
            self.cur = n

    def handle_startendtag(self, tag, attrs):
        self.cur.children.append(Node(tag, attrs, self.cur, self.getpos()[0]))

    def handle_endtag(self, tag):
        n = self.cur
        while n is not None and n.tag != tag:
            n = n.parent
        if n is not None and n.parent is not None:
            self.cur = n.parent

    def handle_data(self, data):
        self.cur.children.append(data)


class Page:
    def __init__(self, site, path):
        self.site = site
        self.path = path
        rel = path.relative_to(SITE_DIR / site).as_posix()
        self.rel = rel
        self.url_path = "/" + (rel[: -len("index.html")] if rel.endswith("index.html") else rel)
        self.source = path.read_text(encoding="utf-8")
        b = Builder()
        b.feed(self.source)
        self.root = b.root
        self.nodes = list(self.root.walk())

    def all(self, tag=None, cls=None, **attrs):
        for n in self.nodes:
            if tag and n.tag != tag:
                continue
            if cls and cls not in n.classes():
                continue
            if any(n.attrs.get(k) != v for k, v in attrs.items()):
                continue
            yield n

    def meta(self, key, value):
        for n in self.all("meta"):
            if n.attrs.get(key) == value:
                return n.attrs.get("content")
        return None

    @property
    def title(self):
        t = next(self.all("title"), None)
        return t.text() if t else None

    @property
    def canonical(self):
        for n in self.all("link"):
            if "canonical" in (n.attrs.get("rel") or "").split():
                return n.attrs.get("href")
        return None

    @property
    def indexable(self):
        return "noindex" not in (self.meta("name", "robots") or "")

    @property
    def url(self):
        return SITES[self.site] + self.url_path

    def jsonld(self):
        out = []
        for n in self.all("script", type="application/ld+json"):
            out.append((n, n.raw()))
        return out

    def ld_objects(self):
        objs = []
        for _, raw in self.jsonld():
            try:
                data = json.loads(raw)
            except ValueError:
                continue
            stack = data if isinstance(data, list) else [data]
            for d in stack:
                if isinstance(d, dict):
                    objs.append(d)
                    objs.extend(x for x in d.get("@graph", []) if isinstance(x, dict))
        return objs

    def faq_visible(self):
        """(question, answer) for each <details> in a .faq list, as visible text."""
        out = []
        for box in self.all(cls="faq"):
            for d in box.walk():
                if d.tag != "details":
                    continue
                summary = next((c for c in d.children if isinstance(c, Node) and c.tag == "summary"), None)
                answer = next((c for c in d.walk() if "faq-a" in c.classes()), None)
                if summary is not None and answer is not None:
                    out.append((summary.text(), answer.text()))
        return out


def faq_jsonld(page):
    return {
        "@context": "https://schema.org",
        "@type": "FAQPage",
        "@id": page.url + "#faq",
        "mainEntity": [
            {"@type": "Question", "name": q, "acceptedAnswer": {"@type": "Answer", "text": a}}
            for q, a in page.faq_visible()
        ],
    }


def sync_faq(path):
    path = pathlib.Path(path).resolve()
    site = path.relative_to(SITE_DIR).parts[0]
    page = Page(site, path)
    block = ('<script type="application/ld+json" id="faq-jsonld">\n'
             + json.dumps(faq_jsonld(page), ensure_ascii=False, indent=2) + "\n</script>")
    src = page.source
    pat = re.compile(r'<script type="application/ld\+json" id="faq-jsonld">.*?</script>', re.S)
    if pat.search(src):
        src = pat.sub(lambda m: block, src, count=1)
    elif "<!--FAQ_LD-->" in src:
        src = src.replace("<!--FAQ_LD-->", block, 1)
    else:
        raise SystemExit(f"{path}: no FAQ JSON-LD block or <!--FAQ_LD--> placeholder")
    path.write_text(src, encoding="utf-8")
    print(f"wrote {len(page.faq_visible())} questions to {path}")


# ------------------------------------------------------------------ the corpus
def csp(site):
    """The directives of the Content-Security-Policy that site's vercel.json sends with every
    page, or None if it sends none."""
    f = SITE_DIR / site / "vercel.json"
    if not f.is_file():
        return None
    for rule in json.loads(f.read_text()).get("headers", []):
        for h in rule.get("headers", []):
            if h.get("key", "").lower() == "content-security-policy":
                out = {}
                for part in h["value"].split(";"):
                    words = part.split()
                    if words:
                        out[words[0]] = " ".join(words[1:])
                return out
    return None


def site_names():
    return [s for s in SITES if (SITE_DIR / s).is_dir() and (not ONLY or s == ONLY)]


def html_files(site):
    base = SITE_DIR / site
    for p in sorted(base.rglob("*.html")):
        if "dist" in p.relative_to(base).parts:
            continue
        yield p


_pages = {}


def pages(site):
    if site not in _pages:
        _pages[site] = [Page(site, p) for p in html_files(site)]
    return _pages[site]


def page_for(site, file):
    for p in pages(site):
        if p.path == file:
            return p
    return None


def target(page, href):
    """(site, file, fragment) for a link to one of the two sites, else None."""
    url = urllib.parse.urljoin(page.url, href)
    parts = urllib.parse.urlsplit(url)
    if parts.scheme not in ("http", "https"):
        return None
    site = HOSTS.get(parts.hostname or "")
    if site is None or site not in site_names():
        return None
    path = urllib.parse.unquote(parts.path) or "/"
    base = SITE_DIR / site
    f = base / path.lstrip("/")
    if path.endswith("/"):
        f = f / "index.html"
    elif not f.exists() and (base / (path.lstrip("/") + ".html")).exists():
        f = base / (path.lstrip("/") + ".html")
    return site, f, urllib.parse.unquote(parts.fragment)


class Pages(unittest.TestCase):
    maxDiff = None

    def each(self, *, indexable=None):
        for site in site_names():
            for p in pages(site):
                if indexable is not None and p.indexable != indexable:
                    continue
                yield p

    def test_one_h1(self):
        for p in self.each():
            with self.subTest(page=f"{p.site}/{p.rel}"):
                self.assertEqual(len(list(p.all("h1"))), 1, "expected exactly one <h1>")

    def test_lang(self):
        for p in self.each():
            with self.subTest(page=f"{p.site}/{p.rel}"):
                html = next(p.all("html"), None)
                self.assertTrue(html is not None and html.attrs.get("lang"), "<html> needs a lang attribute")

    def test_title(self):
        for p in self.each():
            with self.subTest(page=f"{p.site}/{p.rel}"):
                self.assertTrue(p.title, "missing <title>")
                self.assertLessEqual(len(p.title), 60, f"title is {len(p.title)} characters: {p.title!r}")

    def test_description(self):
        for p in self.each(indexable=True):
            with self.subTest(page=f"{p.site}/{p.rel}"):
                d = p.meta("name", "description")
                self.assertTrue(d, "missing meta description")
                self.assertTrue(50 <= len(d) <= 160, f"description is {len(d)} characters")

    def test_canonical(self):
        for p in self.each(indexable=True):
            with self.subTest(page=f"{p.site}/{p.rel}"):
                self.assertEqual(p.canonical, p.url, "canonical URL must be this page on its own host")

    def test_social_tags(self):
        for p in self.each(indexable=True):
            with self.subTest(page=f"{p.site}/{p.rel}"):
                for key in ("og:title", "og:description", "og:image", "og:url", "og:type"):
                    self.assertTrue(p.meta("property", key), f"missing {key}")
                self.assertEqual(p.meta("property", "og:url"), p.canonical, "og:url must match the canonical URL")
                self.assertTrue(p.meta("name", "twitter:card"), "missing twitter:card")
                img = p.meta("property", "og:image") or ""
                t = target(p, img)
                if t:
                    self.assertTrue(t[1].is_file(), f"og:image {img} does not exist")

    def test_jsonld_parses(self):
        for p in self.each():
            for n, raw in p.jsonld():
                with self.subTest(page=f"{p.site}/{p.rel}", line=n.line):
                    try:
                        json.loads(raw)
                    except ValueError as e:
                        self.fail(f"JSON-LD does not parse: {e}")

    def test_unique_ids(self):
        for p in self.each():
            with self.subTest(page=f"{p.site}/{p.rel}"):
                seen = {}
                dups = []
                for n in p.nodes:
                    i = n.attrs.get("id")
                    if i is None:
                        continue
                    if i in seen:
                        dups.append(f"{i} (lines {seen[i]} and {n.line})")
                    seen.setdefault(i, n.line)
                self.assertEqual(dups, [], "duplicate ids")

    def test_links_resolve(self):
        for p in self.each():
            with self.subTest(page=f"{p.site}/{p.rel}"):
                bad = []
                for n in p.nodes:
                    href = n.attrs.get("href") if n.tag in ("a", "link") else None
                    if n.tag in ("img", "script", "source") and n.attrs.get("src"):
                        href = n.attrs["src"]
                    if not href or href.startswith(("mailto:", "tel:", "javascript:", "data:")):
                        continue
                    if n.tag == "link" and (n.attrs.get("rel") or "") in ("preconnect", "dns-prefetch"):
                        continue
                    t = target(p, href)
                    if t is None:
                        continue
                    site, f, frag = t
                    if not f.is_file():
                        bad.append(f"line {n.line}: {href} (no file {f.relative_to(SITE_DIR)})")
                        continue
                    # HTML scrolls to the top for #top when no element has that id
                    if frag and frag.lower() != "top" and f.suffix == ".html":
                        tp = page_for(site, f) or Page(site, f)
                        if not any(m.attrs.get("id") == frag for m in tp.nodes):
                            bad.append(f"line {n.line}: {href} (no #{frag} in {f.relative_to(SITE_DIR)})")
                self.assertEqual(bad, [], "links that do not resolve")

    def test_images(self):
        for p in self.each():
            with self.subTest(page=f"{p.site}/{p.rel}"):
                bad = []
                for n in p.all("img"):
                    if "alt" not in n.attrs:
                        bad.append(f"line {n.line}: {n.attrs.get('src')} has no alt attribute")
                    if not (n.attrs.get("width") and n.attrs.get("height")):
                        bad.append(f"line {n.line}: {n.attrs.get('src')} has no width and height")
                self.assertEqual(bad, [], "images")

    def test_repository_links(self):
        for p in self.each():
            with self.subTest(page=f"{p.site}/{p.rel}"):
                bad = []
                for n in p.all("a"):
                    m = GITHUB.match(n.attrs.get("href") or "")
                    if not m:
                        continue
                    rel = urllib.parse.unquote(m.group(2) or "").rstrip("/")
                    f = REPO / rel
                    ok = f.is_file() if m.group(1) == "blob" else f.is_dir()
                    if not ok:
                        bad.append(f"line {n.line}: {m.group(0)} ({rel or '.'} is not a {'file' if m.group(1) == 'blob' else 'directory'} here)")
                self.assertEqual(bad, [], "GitHub links to master that name no file in this checkout")

    def test_faq_jsonld_matches_visible(self):
        for p in self.each():
            visible = p.faq_visible()
            faqs = [o for o in p.ld_objects() if o.get("@type") == "FAQPage"]
            if not visible and not faqs:
                continue
            with self.subTest(page=f"{p.site}/{p.rel}"):
                self.assertTrue(visible, "FAQPage JSON-LD without a visible question list")
                self.assertEqual(len(faqs), 1, "a visible question list needs one FAQPage JSON-LD block")
                got = [(q.get("name"), (q.get("acceptedAnswer") or {}).get("text")) for q in faqs[0].get("mainEntity", [])]
                self.assertEqual(got, visible, "FAQPage JSON-LD differs from the visible questions; run --sync-faq")

    def test_sitemap(self):
        for site in site_names():
            with self.subTest(site=site):
                f = SITE_DIR / site / "sitemap.xml"
                self.assertTrue(f.is_file(), "no sitemap.xml")
                ns = {"s": "http://www.sitemaps.org/schemas/sitemap/0.9"}
                urls = ET.parse(f).getroot().findall("s:url", ns)
                locs = [u.findtext("s:loc", namespaces=ns) for u in urls]
                self.assertEqual(len(locs), len(set(locs)), "duplicate sitemap entries")
                want = sorted(p.canonical or p.url for p in pages(site) if p.indexable)
                self.assertEqual(sorted(locs), want, "sitemap.xml must list exactly the indexable pages")
                for u in urls:
                    lm = u.findtext("s:lastmod", namespaces=ns)
                    self.assertTrue(lm and re.fullmatch(r"\d{4}-\d{2}-\d{2}", lm), f"{u.findtext('s:loc', namespaces=ns)}: lastmod must be YYYY-MM-DD")

    def test_robots(self):
        for site in site_names():
            with self.subTest(site=site):
                f = SITE_DIR / site / "robots.txt"
                self.assertTrue(f.is_file(), "no robots.txt")
                self.assertIn(f"Sitemap: {SITES[site]}/sitemap.xml", f.read_text(), "robots.txt must name the sitemap")

    def test_no_drafts(self):
        for p in self.each():
            with self.subTest(page=f"{p.site}/{p.rel}"):
                marked = [n.tag for n in p.nodes if "data-draft" in n.attrs]
                self.assertEqual(marked, [], "data-draft marks copy that has not been approved")

    def test_inline_scripts_allowed_by_csp(self):
        # Only scripts the browser runs need a hash: JSON-LD and other data blocks are not run
        inline = re.compile(r"<script(?![^>]*\bsrc=)([^>]*)>(.*?)</script>", re.S)
        runs = re.compile(r"""\btype\s*=\s*["']?(?!(?:text/javascript|application/javascript|module)["'\s>])""", re.I)
        for site in site_names():
            policy = csp(site)
            if policy is None:
                continue
            allowed = set(re.findall(r"'sha256-([A-Za-z0-9+/=]+)'", policy.get("script-src", "")))
            for p in pages(site):
                for attrs, body in inline.findall(p.source):
                    if runs.search(attrs):
                        continue
                    digest = base64.b64encode(hashlib.sha256(body.encode("utf-8")).digest()).decode()
                    with self.subTest(page=f"{site}/{p.rel}", script=body[:60]):
                        self.assertIn(digest, allowed, f"add 'sha256-{digest}' to script-src in {site}/vercel.json")

    def test_home_fragments(self):
        if "makoto-lang.org" not in site_names():
            self.skipTest("needs makoto-lang.org")
        home = Page("makoto-lang.org", SITE_DIR / "makoto-lang.org" / "index.html")
        ids = {n.attrs["id"]: n for n in home.nodes if "id" in n.attrs}
        for frag in ["start", "install-heading", "language", "parallelism", "norito-benchmarks", "evidence",
                     "proofs", "binary-search", "toolchain", "names-h", "roadmap", "first-program"]:
            with self.subTest(fragment=frag):
                self.assertIn(frag, ids, f"#{frag} is linked from outside the page; keep it")
        # These three name particular sections, not their new wrappers
        for frag, heading in [("proofs", "What the seven example packages prove"),
                              ("toolchain", "How a source file becomes a checked program"),
                              ("names-h", "Read the names in a build log")]:
            with self.subTest(fragment=frag):
                node = ids.get(frag)
                self.assertIsNotNone(node)
                text = node.text() if node.tag in ("h1", "h2", "h3") else next(
                    (h.text() for h in node.walk() if h.tag in ("h2", "h3")), "")
                self.assertIn(heading, " ".join(text.split()))

    def test_shared_assets_identical(self):
        names = site_names()
        if len(names) < 2:
            self.skipTest("needs both sites")
        a, b = (SITE_DIR / s / "assets" for s in names[:2])
        for name in SHARED:
            with self.subTest(asset=name):
                self.assertTrue((a / name).is_file(), f"{names[0]} has no assets/{name}")
                self.assertTrue((b / name).is_file(), f"{names[1]} has no assets/{name}")
                self.assertEqual((a / name).read_bytes(), (b / name).read_bytes(),
                                 f"assets/{name} differs; copy it from one site to the other")


def main(argv):
    global ONLY
    args = list(argv[1:])
    if "--sync-faq" in args:
        i = args.index("--sync-faq")
        for path in args[i + 1:]:
            sync_faq(path)
        return 0
    if "--site" in args:
        i = args.index("--site")
        ONLY = args[i + 1]
        del args[i:i + 2]
    unittest.main(argv=[argv[0]] + args, verbosity=1)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
