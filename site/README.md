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

Download generation `0.1.0-proof-compiler.2` uses `makoto-linear/2` during ordinary
compilation. The previous generation can verify version 1 evidence. Package manifests
continue to specify Makoto `0.1.0`. Keep published generations available under their
original directory names.

The source archive contains the 279 recorded compiler inputs, the Rust toolchain identity, the license and
the packaging script. A clean ARM64 macOS build with Rust 1.94.1 reproduced the
compiler identity and the source archive byte for byte. The Rust driver embeds a
build-directory path for optional BLST lookup, so its native binary bytes can
differ across checkout paths. The Makoto release verifier compares program artifacts byte for byte.
[Compiler source archive](makoto-lang.org/dist/v0.1.0-proof-compiler.2/makoto-compiler-source.tar.gz)

The **Package Makoto toolchain** GitHub Actions workflow builds all four archives with
Rust 1.94.1 on packaging changes to the compiler branch and on manual dispatch.
Each job installs its build into a temporary
home, runs the starter and the stdin cases, exercises source diagnostics with an
obsolete Lean proof script present, and checks the installed compiler entry points
against false and missing public contracts. The installed Kamotsu resolves the catalog
pin for `iroha_pasta` through a local registry index. After removing the index and
source checkout, the test moves the package and checks both Vesta files with Git
absent from the search path. Download the four workflow artifacts and
place the archives and checksums in the new distribution directory. Update the installer and the packaging
script to select that directory together. Deploy it with the corresponding installer.

On Apple silicon, use Python 3.11 or newer to build and test the macOS archive locally.

```sh
rustup target add aarch64-apple-darwin
python3 scripts/package-toolchain.py aarch64-apple-darwin --include-source --output built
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
