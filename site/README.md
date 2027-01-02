# Websites

The three sites are static. Each domain directory is its document root.
The five historical [source downloads](#historical-source-downloads) also
have URL rewrites for existing clients.

| Directory | Serves | Contents |
| --- | --- | --- |
| [`makoto-lang.org/`](makoto-lang.org/) | https://makoto-lang.org | Language home page, [tour](makoto-lang.org/learn/), [Makoto for Rust programmers](makoto-lang.org/rust/), [Makoto Learn guide](makoto-lang.org/makoto-learn/), [documentation hub](makoto-lang.org/docs/) with an [error guide](makoto-lang.org/docs/errors/) and a [one-page language reference](makoto-lang.org/docs/language/), [installation guide](makoto-lang.org/install/), shell installer and prebuilt toolchains, brand sheet, 404 page, `sitemap.xml`, `robots.txt` and `llms.txt` |
| [`kamotsu.io/`](kamotsu.io/) | https://kamotsu.io | Kamotsu: quickstart, command reference, manifest, the 76 libraries with search and filters, the planned registry, FAQ, a 404 page, `sitemap.xml`, `robots.txt`, `llms.txt` |
| [`makoto-lang.com/`](makoto-lang.com/) | https://makoto-lang.com | A permanent redirect to makoto-lang.org, path kept |
| [`brand/`](brand/) | not deployed | Sources for the marks, share cards and icons |
| [`tests/`](tests/) | not deployed | `test_pages.py` checks every page; `test_install.py` checks the installer and downloads; `test_catalogue.py` checks the kamotsu.io catalogue |

## Before launch

- The source links and clone command use the public `master` branch,
  which contains the toolchain, examples and specification for these sites.
- **Fonts** load from Google Fonts (Shippori Mincho B1, IBM Plex Sans, IBM Plex Mono, all
  under the SIL Open Font License). To avoid the third-party request, self-host the
  `woff2` files and replace the two `<link>` tags in each page's `<head>`.

## Hosting

Any static host works. Each site directory carries a `CNAME` file for GitHub Pages; other
hosts ignore it.

**makoto-lang.org and kamotsu.io.** Point the host at the directory. Set the host's custom
404 page to `/404.html` if it does not pick it up on its own (Netlify, Cloudflare Pages
and GitHub Pages do).

makoto-lang.org is the Vercel project `makoto-lang-org` in the team `soramitsubots-projects`. It is
not connected to this repository, so a push publishes nothing. Publish a clean checkout of
`site/makoto-lang.org` with `vercel deploy --prod`.

On Vercel, each site's `vercel.json` sends security headers with every response,
including a Content-Security-Policy that allows scripts from the site itself plus inline
scripts by their SHA-256 hashes. On makoto-lang.org the only inline script is the line in each
page's `<head>` that sets `motion` or `still`. **Every inline script that runs must have its
hash in that site's policy**; `test_pages.py` recomputes the hash of each one and fails if the
policy does not list it (JSON and JSON-LD blocks do not run and need none). If you change or add
one, recompute its hash and update the policy:

```sh
printf '%s' "document.documentElement.classList.add(matchMedia('(prefers-reduced-motion: reduce)').matches?'still':'motion')" | openssl dgst -sha256 -binary | base64
```

The policy also allows Google Fonts and nothing else from other hosts, and it blocks
Vercel's preview toolbar. Assets are cached for an hour (CSS and JS) or a week (images),
so a deployment reaches returning visitors within that time.

**makoto-lang.com.** Prefer a redirect at the DNS or CDN level, which needs no hosting:

- Cloudflare: a Redirect Rule for all requests to `makoto-lang.com` with the dynamic target
  `concat("https://makoto-lang.org", http.request.uri.path)`, status 301, query string kept.
  The domain needs a proxied DNS record, such as `A @ 192.0.2.1`, for the rule to see traffic.
- Netlify or Cloudflare Pages: deploy `makoto-lang.com/`; its `_redirects` file sends every
  path to makoto-lang.org with a 301.
- Vercel: deploy `makoto-lang.com/`; its `vercel.json` does the same.
- GitHub Pages cannot send a 301. Its fallback is `index.html` and `404.html`, which redirect
  in the browser with the path, query and fragment kept.
- nginx:

  ```nginx
  server {
      listen 80;
      listen 443 ssl;
      server_name makoto-lang.com www.makoto-lang.com;
      return 301 https://makoto-lang.org$request_uri;
  }
  ```

Add `www.` records for all three domains and redirect them to the bare domains.

## Preview locally

```sh
python3 -m http.server 8418 --directory site/makoto-lang.org
```

```sh
python3 -m http.server 8419 --directory site/kamotsu.io
```

Python's server does not use the custom 404 pages or the headers in `vercel.json`; open
`/404.html` to see them. The
`.claude/launch.json` at the repository root has the same commands for the Claude desktop
app's preview.

## Rebuilding the toolchain downloads

The installer and its versioned archives ship together in the `makoto-lang-org` Vercel
project. The installer fetches archives from the project's permanent public address,
`https://makoto-lang-org.vercel.app/dist/`. Each platform archive
contains `kamotsu`, `makotoc`, the Saniwa verifier sources and the license. The Linux
binaries are statically linked. The macOS archives contain native binaries for each CPU.

Download generation `0.1.0-proof-compiler.4` uses `makoto-linear/3` for new projects.
Kamotsu accepts registry version ranges and can check generated files with
`kamotsu generate --check`. Package manifests still specify Makoto `0.1.0`.
Keep each published generation at its original URL so existing releases can use
their matching compiler.

The [install page](makoto-lang.org/install/index.html#source) links each
platform's source archive and its SHA-256 checksum. All four archives contain
the same 298 compiler inputs, plus the license and packaging script. Each
inventory records the Rust 1.94.1 build host.

The packaging workflow rebuilt both archives byte for byte from the source
archive on each platform. It also installed Kamotsu, resolved the catalog range
for `iroha_pasta`, and checked both generators after relocating the consumer
project and registry cache for offline use.
[Packaging run](https://github.com/soramitsu/makoto/actions/runs/47492046648)

That generation was written in Rust. This page at its
[compiler revision](https://github.com/soramitsu/makoto/blob/61b2e55d59866ccd9332cabebeb625bdacf041c627c22f8175b597a7904d9b68/site/README.md)
has the commands that repeat its builds.

The toolchain of this source tree is written in Makoto. To build its archives for
the platform you are on, run these commands from the repository root. The build
needs a C11 compiler and the POSIX utilities, on Linux with a static musl library
and `CC=musl-gcc`. The installer test needs Python 3.11 or newer. Its registry
check needs Git and network access for the initial fetch.

```sh
sh toolchain/package.sh --source --output built
python3 site/tests/test_install.py --dist built --check-registry
```

The platform archive also contains the programs that `kamotsu` starts, in
`libexec/makoto`. Keep `bin` and `libexec` together when you move it.

### Historical source downloads

The source archives for generations 2 and 4 are preserved at
[the distribution commit](https://github.com/soramitsu/makoto/tree/c617c00112ce23ebf4fbcd80f22a0d41df3c4cc7e1aaa3511807e22c7fca1e34/site/makoto-lang.org/dist).
The install page links directly to the pinned files. The original download
URLs still have callers, so [vercel.json](makoto-lang.org/vercel.json) maps
each one to those same bytes. On other hosts, configure the same five
[external rewrites](https://vercel.com/docs/routing/rewrites). Keep the
checksum files and platform binaries at their original paths.

From the repository root, check the archived bytes against the published
checksums without unpacking them. Run this with Bash, curl, jq and shasum.

```bash
(
  set -euo pipefail
  cd site/makoto-lang.org
  jq -e '.rewrites | length == 5' vercel.json >/dev/null
  jq -r '.rewrites[] | [.source, .destination] | @tsv' vercel.json |
    while IFS=$'\t' read -r url archive; do
      expected=$(cut -d ' ' -f 1 < ".$url.sha256")
      actual=$(curl --proto '=https' -fsS "$archive" | shasum -a 256 | cut -d ' ' -f 1)
      test "$actual" = "$expected"
      printf '%s verified\n' "$url"
    done
)
```

### Native Windows packages

This source tree has no working Windows package yet. Runs of the
[package workflow](../.github/workflows/package-toolchain.yml) from before the
change to Makoto built x64 and ARM64 on matching Windows hosts. Each of their
GitHub artifacts contains `install.ps1`, a ZIP with the two executables and
license, the matching source archive, and checksum sidecars. Windows uses the
embedded proof checker. Those runs compared both archives with fresh builds from
the packaged source and exercised the installer in Windows PowerShell 5.1 and
PowerShell 7.

To exercise the installer with such an artifact, unpack it into `built` and use
the following commands in PowerShell with Python 3.11 or later. On ARM64,
substitute `aarch64` for `x86_64`. The test uses a temporary directory and child
processes.

```powershell
$target = 'x86_64-pc-windows-msvc'
python -B site/tests/test_install_windows.py --dist built --target $target
```

Keep Windows builds separate from the four pinned website downloads.
For a permanent release, select a trusted successful run on `master` and
match each ZIP, installer and source archive against its job summary.
Publish each target's files under a fresh versioned URL with per-target source
directories, then pin the digests in the installation guide. Until then,
the [Windows instructions](makoto-lang.org/install/index.html#windows)
use the GitHub run and its independent checksum record.

## Motion

`assets/motion.css` and `assets/motion.js` add the animation and parallax: the extruded 誠
and 貨, the rising dandara hem, petals and crates, scroll reveals, counters, typed terminals
and hover tilt. On makoto-lang.org they also play the hero's proof card (contract, code,
obligations, then the seal), stamp the closing invitation when its terminal finishes typing,
draw `table[data-chart=pairs]` as paired bars with a button back to the table, and run the
parallel-loop schematic (`figure.par`) for each scenario in its JSON. The guide pages load
them for reveals and the page kanji only.

The hero's 誠 is never covered: on a wide screen the proof card sits below it, and a
`.hero-side` around both sinks as one with the scroll, so the slab's turn and tip toward the
reader keep clear of the card. Check the gap at every width after changing the hero.

Each page that uses them loads them after `site.css` and `ui.css`, and an inline script in its
`<head>` sets `motion`, or `still` when the visitor asks for reduced motion (kamotsu.io's
line also names the site in `data-site`). With `still`, every element stays visible and only
the static depth remains. The hidden "before" states apply only under `html.ready`, which the
script sets once it is observing the page, so nothing stays hidden if it fails; the hero
also appears after 2.5 seconds on its own. The script finds its targets by the pages'
classes, so check the motion after restructuring a section.

Each home page also has an explainer (`.xp`) that plays a toolchain run beside its numbered
steps: `kamotsu check` on the binary search on makoto-lang.org, with a button that changes
`lo = mid + 1` to `lo = mid`, and `kamotsu verify` on the `transfer` release on kamotsu.io,
honest, with an edited source file and with one bit of the executable flipped. The steps and
the outcome of each scenario are page text that reads without the script. The run's
identifiers and messages are in a JSON script beside them, and makoto-lang.org's explainer
takes the loop from the `search.mkt` tab above it. With `still`, the drawing shows the end of
the run, and choosing a step shows the state after it. Each explainer reserves the height of
its tallest stage, caption and outcome (`min-height` on `.xp-stage`, `.xp-cap` and `.xp-outs`),
so playing it or choosing another scenario does not move the page. The button group takes its name from
`data-ctl-label` on the `.xp` (or the heading above it); `data-replay-label`, each output's
`data-label` (with `code` in backticks) and `data-label-aria` supply the other words.

makoto-lang.org's home page has its own script, `assets/home.js`, with styles at the end of
`site.css`. It adds slow folds to the banner behind 誠, the "Break it" button on the proof
card, the 法度 scroll of house rules and the four-call search in the Makoto Learn section. The
messages and measurements it shows come from real runs. After a compiler change, rerun the
commands named beside them: `kamotsu check` on the card's `larger` function with `>=` and with
`<=`, and the commands on the [Makoto Learn guide](makoto-lang.org/makoto-learn/). The page
reads completely without the script, and with `still` nothing moves.

The home page's point clouds are in `assets/scenes.js` and `assets/scenes.css`. Each
`<section class="fly" data-fly="patrol|learn|quakes|chain" style="--len:300">` is a flight about
`--len` hundredths of a screen long. Its words are `.beat` elements, and `data-at="0.3 0.45"` says
which part of the flight shows them. The script pins the section and draws the cloud with WebGL.
Without the script, with `still`, or on a screen under 560px high, the words stand in rows with at
most one still picture. `canvas.orb` is a small cloud the reader can turn.

Every cloud is built and drawn once soon after the page settles, before the reader reaches it. A
browser can scroll a page faster than the page redraws, and a cloud that waits to be seen leaves the
section black when that happens. Keep it that way when you add a scene.

The clouds are drawn from these sources, so update them together with the words beside them:

- 誠 has one point for each obligation in "The record so far" (317 + 2,804 + 4,220).
- The Learn flight calculates the worst error of each straight line `a*x + b` against the sensor in
  `examples/learn-general`. Its counts come from `kamotsu --package examples/learn-general learn
  --item calibration::corrected --as calibration::preview --max-error 1 --out NEW_DIR`.
- The red points on the ring are the queries in the `learn.json` of a run on
  `examples/learn-radial` with `--probes 48`. An index there is `256*y + x`.
- `assets/quakes.bin` holds the 33,889 earthquakes of magnitude 4.8 and above from 2015 to 2025 in
  Seismic Atlas's catalogue, which comes from the USGS (public domain). The Makoto program in
  [`tools/quake_points`](tools/quake_points/src/main.mkt) writes it with `quake_points CATALOG.csv
  NEW_FILE`. It refuses malformed rows and never overwrites a file.

## Interface layer

`assets/ui.css` and `assets/ui.js` hold what every page shares: the header with its mobile
menu (`details.nav-menu`), code blocks with syntax colouring for Makoto, Rust,
shell, TOML and terminal transcripts, copy buttons (a transcript copies its commands only),
tabs (`[data-tabs]` with `[data-tab]` panels, which a URL fragment can select), heading
anchors, the "on this page" scrollspy (`.toc`) and the floating rail (`.toc-float`, shown
from 1440px wide, which takes `.on-dark` over dark bands), the question list (`.faq`, with
Expand all and Collapse all), pointer light on `.ui-card`, and a quick-jump palette on `/` or
⌘K / Ctrl+K built from the page's headings and the site map. Copy buttons say what they copy
(`data-copy-kind="command|commands|code"`, or a `data-copy-label`) and announce the result.
On arrival at a URL fragment, the script settles the target under the header once fonts and
the scripts' controls have changed the layout. Load `ui.js` with `defer` before `motion.js`.
Every page reads completely without it, and `[hidden]` always hides.

kamotsu.io adds its own scripts and styles in `assets/catalogue.*` (the library catalogue) and
`assets/kamotsu.*`.

The two sites carry identical copies of `motion.*` and `ui.*`, and `test_pages.py` fails if
they differ. Edit the makoto-lang.org copies, then:

```sh
cp site/makoto-lang.org/assets/{motion,ui}.* site/kamotsu.io/assets/
```

## Checking the pages

```sh
python3 site/tests/test_pages.py                          # both sites
python3 site/tests/test_pages.py --site makoto-lang.org   # one site
```

It checks each page's single `<h1>`, title and description lengths, canonical URL, Open
Graph and Twitter tags, JSON-LD, unique ids, internal links and fragments (including links
between the sites), image alt text and dimensions, and that GitHub links to `master` name
files in this checkout. It also checks each sitemap against the indexable pages, that the
shared assets match, that no page keeps a `data-draft` marker, that each site's CSP allows
every inline script by its hash, and that the makoto-lang.org home page keeps the fragment ids
other pages link to (`#start`, `#proofs`, `#toolchain`, `#names-h` and the rest). The home page's FAQPage JSON-LD is generated from its visible questions;
after editing them, run:

```sh
python3 site/tests/test_pages.py --sync-faq site/makoto-lang.org/index.html
```

The catalogue is generated from `kamotsu.io/catalogue.json` and `libraries/README.md` by
`python3 site/tools/build_catalogue.py` (`--check` to verify); `python3 site/tests/test_catalogue.py`
checks it, the command reference and the CSP hashes in `kamotsu.io/vercel.json`.

`python3 -m unittest site/tests/…` cannot work, because the `site/` directory shadows Python's
`site` module. Run `python3 site/tests/<file>.py`, or `python3 -m unittest discover -s site/tests`.

## Brand assets

The marks are generated, not drawn by hand. `brand/glyphs.swift` extracts the outlines of
誠 and 貨 from Harano Aji Mincho Heavy (SIL Open Font License 1.1, shipped with TeX Live)
into `brand/glyphs.json`. `brand/build_marks.py` turns those outlines into the SVG marks
and copies them into each site. `brand/render.sh` renders the share cards (`og.png`,
1200×630, plus `og-learn.png`, `og-rust.png`, `og-docs.png` and `og-install.png` for the
guide pages from `cards/og.html?page=…`) and touch icons (`apple-touch-icon.png`, 180×180)
with headless Chrome; `render.sh cards` or `render.sh icons` renders one kind. Each card's
headline and subline are the writer's, in `cards/og.html`; keep them in step with the pages.

```sh
python3 site/brand/build_marks.py
```

```sh
sh site/brand/render.sh
```

To regenerate the outlines, for example to try another weight:

```sh
swiftc -O site/brand/glyphs.swift -o /tmp/glyphs
/tmp/glyphs /usr/local/texlive/2025/texmf-dist/fonts/opentype/public/haranoaji-extra/HaranoAjiMincho-Heavy.otf 誠貨 > site/brand/glyphs.json
```

## Keeping the content true

The acceptance table on makoto-lang.org uses the seven packages' Ofudas for obligation
counts by class and the native proof task list for built-in checker coverage. The Ofuda
drawing uses the `transfer` release's real fields. The terminal examples abridge
`kamotsu check` on the binary search fixture and `kamotsu verify` on the transfer
release. The explainers use `kamotsu proof-coverage` on the search example as written and
with `lo = mid`, and the transfer release's Ofuda with `kamotsu verify` output for the
three scenarios. The library list on kamotsu.io follows `libraries/README.md`.

On makoto-lang.org, the benchmark chart is drawn from the table beneath it, so the table is
the only copy of the numbers; the parallel-loop schematic reads its timings and verdicts
from the JSON beside it, and its caption carries the same figures as text. The tour
(`/learn/`) and the Rust page (`/rust/`) show programs and abridged transcripts from the
0.1.0 toolchain (generation `0.1.0-proof-compiler.4`); rerun them after a compiler change that alters diagnostics or obligation
counts, and keep the Rust output to the rustc version the caption names. The concept table
on `/rust/` and the documentation hub link to sections and files on `master`, which
`test_pages.py` checks exist in this checkout (the fragments of GitHub links are not
checked). `llms.txt` repeats the 0.1 limits from the home page; update both together.
