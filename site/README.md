# Websites

Static sites for the three domains. There is no build step: each domain directory is the
document root as it is deployed.

| Directory | Serves | Contents |
| --- | --- | --- |
| [`makoto-lang.org/`](makoto-lang.org/) | https://makoto-lang.org | The language home page, the brand sheet at `/brand/`, a 404 page |
| [`kamotsu.io/`](kamotsu.io/) | https://kamotsu.io | Kamotsu: commands, manifest, the 29 libraries with a filter, the planned registry, a 404 page |
| [`makoto-lang.com/`](makoto-lang.com/) | https://makoto-lang.com | A permanent redirect to makoto-lang.org, path kept |
| [`brand/`](brand/) | not deployed | Sources for the marks, share cards and icons |

## Before launch

- **Push the repository.** Both sites link into `github.com/soramitsu/makoto` on `master`:
  `kotowari/`, `examples/`, `crates/kamotsu`, `libraries/README.md`. Today that public
  repository holds only `LICENSE` and `README.md`, so those links return 404 and the
  `git clone` instructions on makoto-lang.org don't work yet. The 29 library repositories
  are public and their links work.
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

The pages quote the repository: the acceptance table on makoto-lang.org comes from the
seven packages' Ofudas (obligation counts by class) and the README's table of hand-written
proofs. The Ofuda drawing uses the `transfer` release's real fields. The two terminal
transcripts use the exact status messages of `crates/kamotsu/src/release.rs` and
`verify.rs`, abridged and with digests shortened, as their captions say. The library list
on kamotsu.io follows `libraries/README.md`. When any of those change, update the pages.
