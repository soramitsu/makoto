# Websites

Static sites for the three domains. There is no build step: each domain directory is the
document root as it is deployed.

| Directory | Serves | Contents |
| --- | --- | --- |
| [`makoto-lang.org/`](makoto-lang.org/) | https://makoto-lang.org | Language home page, [installation guide](makoto-lang.org/install/), shell installer and prebuilt toolchains, brand sheet and 404 page |
| [`kamotsu.io/`](kamotsu.io/) | https://kamotsu.io | Kamotsu: commands, manifest, the 34 libraries with a filter, the planned registry, a 404 page |
| [`makoto-lang.com/`](makoto-lang.com/) | https://makoto-lang.com | A permanent redirect to makoto-lang.org, path kept |
| [`brand/`](brand/) | not deployed | Sources for the marks, share cards and icons |

## Before launch

- The source links and clone command use the public `makoto-0.1-and-websites` branch,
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

Python's server does not use the custom 404 pages; open `/404.html` to see them. The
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

Each platform has a source archive under `source/<target>/` in the distribution
directory. All four contain the same 298 compiler inputs, plus the license and
packaging script. Each inventory records the Rust 1.94.1 build host. The install
page links each archive and its SHA-256 checksum.
[Source downloads](makoto-lang.org/install/index.html#source)

The packaging workflow rebuilt both archives byte for byte from the source
archive on each platform. It also installed Kamotsu, resolved the catalog range
for `iroha_pasta`, and checked both generators after relocating the consumer
project and registry cache for offline use.
[Packaging run](https://github.com/soramitsu/makoto/actions/runs/47492046648)

To repeat the Apple silicon build, run these commands from the qualified compiler
checkout with Python 3.11 or newer. The registry check needs Git and network
access for the initial fetch.
[Compiler revision](https://github.com/soramitsu/makoto/tree/61b2e55d59866ccd9332cabebeb625bdacf041c627c22f8175b597a7904d9b68)

```sh
rustup toolchain install 1.94.1 --profile minimal --target aarch64-apple-darwin
RUSTUP_TOOLCHAIN=1.94.1 python3 scripts/package-toolchain.py aarch64-apple-darwin --include-source --output built
python3 site/tests/test_install.py --dist built --check-registry
```

## Motion

`assets/motion.css` and `assets/motion.js` add the animation and parallax to both home
pages: the extruded 誠 and 貨, the rising dandara hem, petals and crates, scroll reveals, counters,
typed terminals and hover tilt. The two sites carry identical copies, so edit one and copy
it to the other. Each home page loads them after `site.css`, and an inline script in its
`<head>` names the site and sets `motion`, or `still` when the visitor asks for reduced motion.
With `still`, every element stays visible and only the static depth remains. If the script
fails to load, the hero appears after 2.5 seconds and the rest of the page is unaffected. The script finds its targets by the pages' classes, so check the motion after
restructuring a section.

Each home page also has an explainer (`.xp`) that plays a toolchain run beside its numbered
steps: `kamotsu check` on the binary search on makoto-lang.org, with a button that changes
`lo = mid + 1` to `lo = mid`, and `kamotsu verify` on the `transfer` release on kamotsu.io,
honest, with an edited source file and with one bit of the executable flipped. The steps and
the outcome of each scenario are page text that reads without the script. The run's
identifiers and messages are in a JSON script beside them, and makoto-lang.org's explainer
takes the loop from the `search.mkt` tab above it. With `still`, the drawing shows the end of
the run, and choosing a step shows the state after it.

```sh
cp site/makoto-lang.org/assets/motion.* site/kamotsu.io/assets/
```

## Brand assets

The marks are generated, not drawn by hand. `brand/glyphs.swift` extracts the outlines of
誠 and 貨 from Harano Aji Mincho Heavy (SIL Open Font License 1.1, shipped with TeX Live)
into `brand/glyphs.json`. `brand/build_marks.py` turns those outlines into the SVG marks
and copies them into each site. `brand/render.sh` renders the share cards (`og.png`,
1200×630) and touch icons (`apple-touch-icon.png`, 180×180) with headless Chrome.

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
