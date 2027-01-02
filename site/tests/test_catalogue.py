#!/usr/bin/env python3
"""Check the library catalogue on kamotsu.io against libraries/README.md, and the kamotsu.io files
that depend on it.

Run directly or with unittest, from any directory (Python 3.11 or newer, standard library only):

    python3 site/tests/test_catalogue.py
    python3 -m unittest discover -s site/tests -p test_catalogue.py

(The directory name site/ shadows Python's site module, so unittest cannot take the file path.)

The page is read with html.parser and the README with its own regular expression, so these checks
do not rely on the generator's parsing. Beyond the catalogue they check the interface strings the
generator embeds for catalogue.js, the provisional-copy register in catalogue.json, the command
reference against the kamotsu command dispatcher, llms.txt, the Content-Security-Policy hashes in
vercel.json and the sitemap date. site/tests/test_pages.py checks what every page shares.
"""

from __future__ import annotations

import base64
import hashlib
import importlib.util
import json
import re
import subprocess
import sys
import tomllib
import unittest
from collections import Counter
from html.parser import HTMLParser
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
README = ROOT / "libraries" / "README.md"
SOURCES = ROOT / "libraries" / "sources.toml"
SITE = ROOT / "site" / "kamotsu.io"
PAGE = SITE / "index.html"
DATA = SITE / "catalogue.json"
SCRIPT = ROOT / "site" / "tools" / "build_catalogue.py"
NOT_FOUND = SITE / "404.html"
LLMS = SITE / "llms.txt"
VERCEL = SITE / "vercel.json"
SITEMAP = SITE / "sitemap.xml"
CLI = ROOT / "toolchain" / "commands" / "main.mkt"
DRIVER = ROOT / "toolchain" / "driver" / "dr_main.mkt"

ROW = re.compile(r"^\|\s*\[([a-z0-9_]+)\]\((https://[^)\s]+)\)\s*\|")
STATED = re.compile(r"(?<![\w.,])(\d+)\s+(?:source\s+|Makoto\s+)?librar(?:y|ies)\b")
VOID = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "source", "track", "wbr"}


def readme_packages() -> dict[str, str]:
    """Package name to repository URL, from the README's package table."""
    rows: dict[str, str] = {}
    in_table = False
    for line in README.read_text(encoding="utf-8").splitlines():
        if re.match(r"^\|\s*Package\s*\|\s*Implemented surface\s*\|", line):
            in_table = True
            continue
        if in_table:
            if not line.startswith("|"):
                break
            m = ROW.match(line)
            if m:
                if m[1] in rows:
                    raise AssertionError(f"{m[1]} appears twice in the README table")
                rows[m[1]] = m[2]
    return rows


class Page(HTMLParser):
    """Collects what the checks need from index.html."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.stack: list[tuple[str, dict[str, str]]] = []
        self.ids: list[str] = []
        self.packages: list[dict] = []  # {id, cat, name, href, dep}
        self.shelves: list[str] = []
        self.chips: list[tuple[str, str]] = []  # (data-cat, count text)
        self.metas: list[str] = []
        self.ld: list[str] = []
        self.text: list[str] = []
        self.counts: list[str] = []
        self.snippets: list[str] = []
        self.data_blocks: dict[str, str] = {}  # id of a <script type="application/json"> to its text
        self.shelf_heads: list[dict] = []  # {cat, label, blurb}
        self.commands: list[dict] = []  # {id, text}
        self.total = None
        self._chip: list | None = None

    def _in(self, tag: str, cls: str | None = None) -> dict[str, str] | None:
        for t, a in reversed(self.stack):
            if t == tag and (cls is None or cls in a.get("class", "").split()):
                return a
        return None

    def handle_starttag(self, tag, attrs):
        a = {k: v or "" for k, v in attrs}
        if "id" in a:
            self.ids.append(a["id"])
        cls = a.get("class", "").split()
        if tag == "meta" and a.get("name", a.get("property")) in ("description", "og:description", "twitter:description"):
            self.metas.append(a.get("content", ""))
        if tag == "div" and "catalogue" in cls:
            self.total = a.get("data-total")
        if tag == "li" and "pkg" in cls:
            self.packages.append({"id": a.get("id", ""), "cat": a.get("data-cat", ""), "name": None, "href": None, "source": None, "dep": None})
        if tag == "section" and "shelf" in cls:
            self.shelves.append(a.get("data-cat", ""))
            self.shelf_heads.append({"cat": a.get("data-cat", ""), "label": "", "blurb": ""})
        if tag == "tr" and a.get("id", "").startswith("cmd-"):
            self.commands.append({"id": a["id"], "text": ""})
        if tag == "a" and self._in("h4") is not None and self._in("li", "pkg") is not None:
            self.packages[-1]["href"] = a.get("href")
            self.packages[-1]["name"] = ""
        if tag == "a" and "pkg-src" in cls and self._in("li", "pkg") is not None:
            self.packages[-1]["source"] = a.get("href")
        if tag == "button" and "pkg-copy" in cls:
            self.packages[-1]["dep"] = a.get("data-dep")
        if tag == "a" and "chip" in cls:
            self._chip = [a.get("data-cat", ""), ""]
        if tag not in VOID:
            self.stack.append((tag, a))

    def handle_endtag(self, tag):
        if tag in VOID:
            return
        while self.stack:
            t, a = self.stack.pop()
            if tag == "a" and t == "a" and self._chip is not None and "chip" in a.get("class", "").split():
                self.chips.append(tuple(self._chip))
                self._chip = None
            if t == tag:
                break

    def handle_data(self, data):
        script = self._in("script")
        if script is not None:
            if script.get("type") == "application/ld+json":
                self.ld.append(data)
            elif script.get("type") == "application/json" and script.get("id"):
                self.data_blocks[script["id"]] = self.data_blocks.get(script["id"], "") + data
            return
        if self._in("style") is not None:
            return
        self.text.append(data)
        if self._in("a") is not None and self._in("h4") is not None and self._in("li", "pkg") is not None:
            self.packages[-1]["name"] += data
        if self._chip is not None and self._in("small") is not None:
            self._chip[1] += data
        span = self._in("span")
        if span is not None and "data-lib-count" in span:
            self.counts.append(data)
        pre = self._in("pre")
        if pre is not None and pre.get("id") == "dependency-example":
            self.snippets.append(data)
        if self._in("div", "shelf-head") is not None:
            if self._in("h3") is not None:
                self.shelf_heads[-1]["label"] += data
            elif self._in("p") is not None:
                self.shelf_heads[-1]["blurb"] += data
        code = self._in("code", "cmd")
        if code is not None and self._in("tr") is not None and self.commands:
            self.commands[-1]["text"] += data


def load_generator():
    spec = importlib.util.spec_from_file_location("build_catalogue", SCRIPT)
    module = importlib.util.module_from_spec(spec)
    sys.modules.setdefault("build_catalogue", module)
    spec.loader.exec_module(module)
    return module


def parse_page() -> Page:
    p = Page()
    p.feed(PAGE.read_text(encoding="utf-8"))
    p.close()
    return p


class CatalogueTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.readme = readme_packages()
        cls.page = parse_page()
        cls.data = json.loads(DATA.read_text(encoding="utf-8"))

    def test_generator_check_passes(self):
        r = subprocess.run([sys.executable, str(SCRIPT), "--check"], capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

    def test_readme_has_packages(self):
        self.assertGreater(len(self.readme), 0)

    def test_page_lists_each_readme_package_once(self):
        names = [p["name"] for p in self.page.packages]
        dupes = [n for n, k in Counter(names).items() if k > 1]
        self.assertEqual(dupes, [], "listed more than once")
        self.assertEqual(sorted(names), sorted(self.readme), "the page and the README list different packages")
        for p in self.page.packages:
            self.assertEqual(p["id"], f"lib-{p['name']}")
            self.assertEqual(p["href"], self.readme[p["name"]], f"{p['name']} links to the wrong repository")
            self.assertEqual(p["source"], self.readme[p["name"]], f"{p['name']} has the wrong source link")

    def test_ids_are_unique(self):
        dupes = [i for i, k in Counter(self.page.ids).items() if k > 1]
        self.assertEqual(dupes, [], "duplicate id attributes")
        lib_ids = [i for i in self.page.ids if i.startswith("lib-") and i[4:] in self.readme]
        self.assertEqual(len(lib_ids), len(self.readme))

    def test_categories_are_defined(self):
        defined = [c["id"] for c in self.data["categories"]]
        self.assertEqual(len(defined), len(set(defined)), "a category is defined twice")
        used = {p["cat"] for p in self.page.packages}
        self.assertLessEqual(used, set(defined), f"undefined categories: {used - set(defined)}")
        self.assertLessEqual(set(self.page.shelves), set(defined))
        self.assertEqual(sorted(self.page.shelves), sorted(used), "every category in use has one shelf")
        chip_cats = [c for c, _ in self.page.chips if c]
        self.assertEqual(sorted(chip_cats), sorted(used), "every category in use has one chip")
        self.assertEqual(sorted(self.data["packages"]), sorted(self.readme), "catalogue.json and the README list different packages")

    def test_chip_counts(self):
        per = Counter(p["cat"] for p in self.page.packages)
        for cat, count in self.page.chips:
            expected = len(self.readme) if cat == "" else per[cat]
            self.assertEqual(int(count), expected, f"chip {cat or 'All'}")

    def test_stated_counts_equal_the_real_count(self):
        n = len(self.readme)
        self.assertEqual(self.page.total, str(n), "data-total")
        self.assertTrue(self.page.counts, "the page has no <span data-lib-count>")
        for c in self.page.counts:
            self.assertEqual(c.strip(), str(n), "a data-lib-count span")
        stated = [m for t in self.page.metas + ["".join(self.page.text)] for m in STATED.findall(t)]
        self.assertTrue(stated, "no stated library count found")
        for m in stated:
            self.assertEqual(int(m), n, f"the page states {m} libraries; the README lists {n}")

    def test_json_ld(self):
        blocks = [json.loads(b) for b in self.page.ld if b.strip()]
        lists = [b for b in blocks if b.get("@type") == "ItemList"]
        self.assertEqual(len(lists), 1, "one ItemList")
        doc = lists[0]
        self.assertEqual(doc["@context"], "https://schema.org")
        items = doc["itemListElement"]
        self.assertEqual(doc["numberOfItems"], len(self.readme))
        self.assertEqual(len(items), len(self.readme))
        self.assertEqual([i["position"] for i in items], list(range(1, len(items) + 1)))
        names = [i["item"]["name"] for i in items]
        self.assertEqual(sorted(names), sorted(self.readme))
        self.assertEqual(names, [p["name"] for p in self.page.packages], "JSON-LD follows the page order")
        for i in items:
            item = i["item"]
            self.assertEqual(i["@type"], "ListItem")
            self.assertEqual(item["@type"], "SoftwareSourceCode")
            self.assertEqual(item["codeRepository"], self.readme[item["name"]])
            self.assertEqual(item["license"], "https://www.apache.org/licenses/LICENSE-2.0")
            self.assertEqual(item["url"], f"https://kamotsu.io/#lib-{item['name']}")
            self.assertEqual(item["description"], self.data["packages"][item["name"]]["description"])

    def test_dependency_lines_follow_the_documented_form(self):
        readme_text = README.read_text(encoding="utf-8")
        documented = 'norito = { path = "../../libraries/norito" }'
        self.assertIn(documented, readme_text, "the README's dependency example changed")
        self.assertIn(documented, "".join(self.page.snippets), "the page's Add a dependency example changed")
        for p in self.page.packages:
            self.assertEqual(p["dep"], documented.replace("norito", p["name"]))

    def test_descriptions_are_short(self):
        for name, entry in self.data["packages"].items():
            self.assertLessEqual(len(entry["description"].split()), 14, name)

    def test_generator_refuses_disagreeing_lists(self):
        bc = load_generator()
        readme = bc.parse_readme(README.read_text(encoding="utf-8"))
        data = bc.load_data(DATA)
        missing = json.loads(json.dumps(data))
        gone = sorted(missing["packages"])[0]
        del missing["packages"][gone]
        with self.assertRaisesRegex(bc.CatalogueError, re.escape(gone)):
            bc.reconcile(readme, missing, None)
        extra = json.loads(json.dumps(data))
        extra["packages"]["not_a_library"] = {"category": data["categories"][0]["id"], "description": "x"}
        with self.assertRaisesRegex(bc.CatalogueError, "not_a_library"):
            bc.reconcile(readme, extra, None)

    def test_generator_rewrites_a_stale_page(self):
        bc = load_generator()
        packages = bc.reconcile(bc.parse_readme(README.read_text(encoding="utf-8")), bc.load_data(DATA), None)
        page = PAGE.read_text(encoding="utf-8")
        stale = page.replace(f"<span data-lib-count>{len(packages)}</span>", "<span data-lib-count>34</span>", 1)
        stale = stale.replace(f'id="lib-{packages[0].name}"', 'id="lib-removed"', 1)
        self.assertNotEqual(stale, page)
        self.assertEqual(bc.build(stale, packages, bc.load_data(DATA)), page)

    def test_shelves_and_chips_use_the_category_copy(self):
        cats = {c["id"]: c for c in self.data["categories"]}
        for head in self.page.shelf_heads:
            self.assertEqual(head["label"].strip(), cats[head["cat"]]["label"], head["cat"])
            self.assertEqual(head["blurb"].strip(), cats[head["cat"]]["blurb"], head["cat"])
        chips = dict(self.page.chips)
        for cat in self.page.shelves:
            self.assertIn(cat, chips)
        self.assertEqual([h["cat"] for h in self.page.shelf_heads], self.page.shelves)
        self.assertIn(f"cat-{self.page.shelves[0]}", self.page.ids)

    def test_interface_strings_reach_the_script(self):
        bc = load_generator()
        strings = self.data["strings"]
        self.assertEqual(sorted(strings), sorted(set(strings)))
        for key in bc.STRINGS:
            self.assertIsInstance(strings.get(key), str, f"strings.{key}")
            self.assertTrue(strings[key], f"strings.{key} is empty")
        block = self.page.data_blocks.get("catalogue-strings")
        self.assertIsNotNone(block, "the page has no #catalogue-strings block")
        self.assertNotIn("</", block, "a string could end the script element")
        self.assertEqual(json.loads(block), {k: strings[k] for k in bc.SCRIPT_STRINGS})

    def test_provisional_copy_is_registered(self):
        """Every string the writer has not approved is listed, and every listed key exists."""
        self.assertIsInstance(self.data.get("copy_status"), str)
        provisional = self.data.get("provisional")
        self.assertIsInstance(provisional, list)
        self.assertEqual(len(provisional), len(set(provisional)), "a key is listed twice")
        cats = {c["id"]: c for c in self.data["categories"]}
        for ref in provisional:
            parts = ref.split(".")
            if parts[0] == "strings":
                self.assertEqual(len(parts), 2, ref)
                self.assertIn(parts[1], self.data["strings"], ref)
            else:
                self.assertEqual((parts[0], len(parts)), ("categories", 3), ref)
                self.assertIn(parts[1], cats, ref)
                self.assertIn(parts[2], cats[parts[1]], ref)

    def test_command_reference_lists_supported_commands(self):
        """Each command in the reference is one the 0.1 dispatcher runs; none it refuses appears."""
        source = CLI.read_text(encoding="utf-8")
        dispatch = source.split("\nfn dispatch(", 1)[1].split("\n}", 1)[0]
        refused = re.search(r'if one_of\(b"([a-z -]+)",&command\) \{\s*'
                            r'let words = cert_text::fill\(b"`kamotsu \{\}` is not supported', dispatch)
        self.assertIsNotNone(refused, "the dispatcher no longer names its unsupported commands")
        refused = set(refused[1].split())
        self.assertTrue({"add", "publish"} <= refused)
        # A delegated command must pass the entry gate and have a driver branch.
        self.assertIn("if one_of(&COMPILED,&command) { return dr_main::run(", dispatch)
        compiled = re.search(r'^const COMPILED: .*? = b"([a-z -]+)";', source, re.M)
        self.assertIsNotNone(compiled)
        driver = DRIVER.read_text(encoding="utf-8").split("\npub fn run(", 1)[1].split("\n}", 1)[0]
        branch = re.compile(r'(?:if |\|\| )is\(&command,b"([a-z-]+)"\)')
        delegated = set(branch.findall(driver))
        self.assertEqual(set(compiled[1].split()), delegated)
        arms = set(branch.findall(dispatch)) | delegated
        self.assertFalse(arms & refused)
        self.assertTrue(self.page.commands, "the page has no command reference")
        seen = set()
        for row in self.page.commands:
            words = row["text"].split()
            self.assertEqual(words[0], "kamotsu", row["id"])
            self.assertIn(words[1], arms, f"{row['id']}: `kamotsu {words[1]}` is not dispatched")
            self.assertNotIn(words[1], refused, row["id"])
            self.assertTrue(row["id"].startswith(f"cmd-{words[1]}"), row["id"])
            self.assertNotIn(row["text"], seen, "listed twice")
            seen.add(row["text"])
            self.assertIn(f"{row['id']}-c", self.page.ids, "the copy button names the command's id")
        for word in refused:
            self.assertNotIn(f"cmd-{word}", self.page.ids)

    def test_llms_txt_states_the_real_count(self):
        text = LLMS.read_text(encoding="utf-8")
        self.assertTrue(text.startswith("# Kamotsu\n"), "llms.txt starts with its H1")
        self.assertRegex(text, r"(?m)^> ", "llms.txt has a summary blockquote")
        stated = re.findall(r"(?<![\w.,])(\d+)(?:\s+[\w.-]+){0,3}\s+librar(?:y|ies)\b", text)
        self.assertTrue(stated, "llms.txt states no library count")
        for m in stated:
            self.assertEqual(int(m), len(self.readme), f"llms.txt states {m} libraries")

    def test_content_security_policy_hashes(self):
        """vercel.json allows exactly the inline scripts the pages run, and sets headers only."""
        conf = json.loads(VERCEL.read_text(encoding="utf-8"))
        self.assertEqual(set(conf), {"headers"}, "vercel.json sets headers only: no redirects or rewrites")
        everything = [h for h in conf["headers"] if h["source"] == "/(.*)"]
        self.assertEqual(len(everything), 1)
        values = {h["key"]: h["value"] for h in everything[0]["headers"]}
        for key in ("X-Content-Type-Options", "Referrer-Policy", "X-Frame-Options", "Content-Security-Policy"):
            self.assertIn(key, values)
        policy = dict(d.strip().split(" ", 1) for d in values["Content-Security-Policy"].split(";") if d.strip())
        script_src = policy["script-src"].split()
        self.assertNotIn("'unsafe-inline'", script_src)
        allowed = {t.strip("'") for t in script_src if t.startswith("'sha256-")}
        needed = set()
        for page in (PAGE, NOT_FOUND):
            for attrs, body in re.findall(r"<script(\s[^>]*)?>(.*?)</script>", page.read_text(encoding="utf-8"), re.S):
                kind = re.search(r'type="([^"]+)"', attrs or "")
                if "src=" in (attrs or "") or (kind and kind[1] not in ("module", "text/javascript")):
                    continue
                needed.add("sha256-" + base64.b64encode(hashlib.sha256(body.encode("utf-8")).digest()).decode())
        self.assertTrue(needed)
        self.assertEqual(allowed, needed, "script-src hashes and the pages' inline scripts differ")
        self.assertIn("'self'", policy["connect-src"], "404.html reads /catalogue.json")
        assets = [h for h in conf["headers"] if h["source"].startswith("/assets/")]
        self.assertTrue(assets)
        for rule in assets:
            self.assertEqual([h["key"] for h in rule["headers"]], ["Cache-Control"])

    def test_sitemap_has_a_date(self):
        text = SITEMAP.read_text(encoding="utf-8")
        self.assertRegex(text, r"<loc>https://kamotsu\.io/</loc><lastmod>\d{4}-\d{2}-\d{2}</lastmod>")

    def test_not_found_page_reads_the_catalogue_shape(self):
        """404.html looks a mistyped library path up in catalogue.json by package name."""
        page = NOT_FOUND.read_text(encoding="utf-8")
        self.assertIn("fetch('/catalogue.json')", page)
        self.assertIn("data.packages", page)
        self.assertIsInstance(self.data["packages"], dict)
        for name, entry in self.data["packages"].items():
            self.assertRegex(name, r"^[a-z][a-z0-9_]*$")
            self.assertIsInstance(entry["description"], str)

    def test_sources_pin_the_same_packages(self):
        with SOURCES.open("rb") as f:
            pinned = tomllib.load(f)["libraries"]
        self.assertEqual(sorted(pinned), sorted(self.readme))
        for name, entry in pinned.items():
            self.assertEqual(entry["url"].removesuffix(".git"), self.readme[name], name)


if __name__ == "__main__":
    unittest.main(verbosity=2)
