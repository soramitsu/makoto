# Security review: Makoto 0.2 protocol libraries and the C host runtime

Date: 2026-12-18. Toolchain: frozen `K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu`.

Scope:
- the libraries `http1`, `h2`, `tokio`, `url`, `ipaddr`, `language_tags`, `chrono`, `percent_encoding` and `memchr` under `makoto/libraries/`;
- the C host runtime: `crates/makoto-cgen/src/host_net.c`, with the parts of `rt_sched.c` and `host_io.c` it relies on.

Everything under `makoto/libraries` and `niue-payments` was treated as read-only. Every probe, script and captured input is under `makoto/libraries/REVIEW/protocols/`. All network traffic stayed on loopback. Throwaway keys and certificates were made with `openssl` in a temporary directory using `tls/make_pki.sh`.

Python is `/opt/homebrew/bin/python3.12`. Each probe package keeps its own witness store (`XDG_CACHE_HOME=<probe>/target/xdg-cache`).

## Findings

| # | Severity | Library / file | Finding | Reproduction |
|---|---|---|---|---|
| F1 | Medium | tokio, `host_net.c` | An empty trust input fails open. On the client, empty `roots` (an empty roots file included) silently switches to OpenSSL's default store, which `SSL_CERT_FILE` / `SSL_CERT_DIR` or the Homebrew `cert.pem` control. On the server, empty `client_roots` silently turns client-certificate authentication off. | `tls/tls_review.py` (2 FAIL rows) |
| F2 | Low | `host_net.c` `client_bind` | Name checks accept a certificate whose only name is a subject CN (no SAN), and partial wildcards (`f*.example.test` matches `foo.example.test`). The Rust services (rustls/webpki) reject both. | `tls/tls_review.py` (2 DIFFERS rows) |
| F3 | Low | http1 `h1_chunked.mkt` | Nothing limits wire bytes per decoded byte in a chunked body. Each size line may carry up to `max_line` (4,096) bytes of extension or leading zeros, so a `max_body` of B lets the decoder read about B × 4 KiB. Same class as Go CVE-2023-39326. | `http1/chunk_ext.py` (4,087× accepted) |
| F4 | Low (proof strength) | http1 `h1_cors.spec.mkt` | The proved contracts of `cors_origin_allowed`, `cors_preflight` and `cors_actual` do not contain the security property their doc comments state: an allowed result does not imply the origin is on the allow-list. Copies that allow every origin pass `kamotsu check` with the same `ensures`. | `cors_contract_probe/` (`check` passes) |
| F5 | Info (documented) | memchr `find` / `rfind` | Search is quadratic. Measured: 1 MiB haystack with a 4 KiB needle takes 62 s; with a 1 KiB needle, 19 s. No library or `niue-makoto` package depends on `memchr` today, so no attacker-controlled path exists yet. | `memchr_probe/measure.sh` |

I found nothing with a security effect in `h2` (code reading only), `url` (probed), `ipaddr`, `language_tags`, `chrono` or `percent_encoding` (contracts and code read). The brief assumed each library has at least one defect its own tests miss; for these six I did not find one, and I report them as sound rather than pad the list with style issues. What I examined is listed below.

The HTTP/1 head and framing parser (84 smuggling cases, 0 contradictions) and tokio's descriptor and deadline handling (10,000-iteration leak runs and deadline probes) were also clean. The findings in those two libraries are elsewhere: chunked overhead and CORS contracts in http1, trust-input handling in tokio.

---

## F1 (Medium): empty trust input fails open (client and server)

**Where.**
- `crates/makoto-cgen/src/host_net.c:503-506` (`mk_os_tls_client`):
  ```c
  SSL_CTX *ctx = tls_context(true, false);
  ...
  err = ca_len ? load_roots(ctx, ca, ca_len)
               : SSL_CTX_set_default_verify_paths(ctx) == 1 ? 0 : -ENOMEM;
  ```
- `host_net.c:553-554` and `:572` (`mk_os_tls_server`): `tls_context(ca_len != 0, true)` sets neither `SSL_VERIFY_PEER` nor `FAIL_IF_NO_PEER_CERT` when `ca_len == 0`. The post-handshake check `(ca_len && !verified_peer(ssl))` is skipped too.
- Library surface: `libraries/tokio/src/socket.mkt:281-292` (`tls_client`) and `:312-322` (`tls_server`) pass empty slices straight through. `socket.spec.mkt:194-200` documents "the default store when empty". `:209-213` documents "A nonempty `client_roots` requires a client certificate". The behaviour is documented, but nothing marks it as a hazard, and the API cannot tell "no roots given" from "the roots file was empty".

**Reference.**
- The Rust code this port replaces refuses both cases: `niue-core/operator-gateway/src/config.rs:317-332` and `:366-394`.
- `read_file` there refuses an empty CA file (lines 327-330: "runtime file is empty or too large").
- `mtls_client` builds reqwest with `.tls_built_in_root_certs(false).add_root_certificate(root)`, so a single private CA is trusted and nothing else.
- OpenSSL's `SSL_CTX_set_default_verify_paths` reads the `SSL_CERT_FILE` and `SSL_CERT_DIR` environment variables, falling back to `OPENSSLDIR` (here `/opt/homebrew/etc/openssl@3/cert.pem`, about 150 public CAs). `host_net.c:300-309` documents this.

**Impact.**
- Client: a service whose CA file is empty (a failed secret mount or a truncated file) stops pinning its private CA. It then trusts every public CA, or whatever file the process environment names, without any error. Any publicly issued certificate for the internal name passes.
- Server: the same mistake on the mTLS listener drops client authentication entirely. Anonymous clients complete the handshake and are served.
- Both fail open with no signal to the caller.

**Reproduction.**
```sh
cd /Users/takemiyamakoto/soramitsudev/makoto/libraries/REVIEW/protocols/tls
sh make_pki.sh /tmp/pki            # any empty temp dir; prints "pki ready"
/opt/homebrew/bin/python3.12 tls_review.py /tmp/pki
```
Output, 39 cases (full log in `tls/tls_review.log`):
```
FAIL client: empty roots, SSL_CERT_FILE=ca.pem in the environment (must not widen trust) expect=reject got=accept
FAIL server: CLIENT_CA file that is empty, client without a certificate (must not turn mTLS off) expect=reject got=accept
     [conn handshake ok alpn none peer_certificate_bytes 0 | conn echoed hello]
```
The same matrix shows that every other trust input fails closed:
- a garbage roots file, a CA followed by a corrupt block, and a key-only file are refused (status -22);
- a garbage CLIENT_CA file is refused (-22).

**Smallest fix.**
- In `socket.mkt` `tls_client`: return `Err(refused(EINVAL))` when `roots.len() == 0`. If the system store is ever wanted, give it a separate explicit flag. In that case `host_net.c` should load one fixed path with `X509_STORE_load_file` rather than call `SSL_CTX_set_default_verify_paths`, so the environment cannot change the trust set.
- In `socket.mkt` `tls_server`: add `require_client_cert: bool`, and refuse when it is true and `client_roots` is empty. If the signature cannot change, provide a separate `tls_server_mtls` that refuses empty roots.

## F2 (Low): CN fallback and partial wildcards in name checks

**Where.** `host_net.c:338-346` (`client_bind`) calls `SSL_set1_host(ssl, name)` without `SSL_set_hostflags`. With OpenSSL's default flags:
- the subject CN is consulted when the certificate has no DNS SAN;
- a partial wildcard label such as `f*` is accepted.

**Reference.**
- RFC 9525 drops the subject CN as a source of identity (CN-IDs are no longer matched). Its §6.3 allows a wildcard only as the complete left-most label. RFC 6125 §7.2 already discouraged partial wildcards.
- The Rust services use reqwest with rustls/webpki, which never looks at the CN and rejects partial wildcards.

**Reproduction.** Same command as F1. Two rows differ from webpki:
```
DIFFERS client: no SAN, CN=localhost, verify localhost (webpki rejects)            expect=reject got=accept
DIFFERS client: partial wildcard f*.example.test, verify foo.example.test (webpki rejects) expect=reject got=accept
```
A third DIFFERS row, a trailing dot (`localhost.`), is refused. That fails closed and is harmless.

Exploiting either accepted case needs a trusted CA to issue such a certificate, hence Low. It still widens what a private CA's mistakes can authorise, relative to the Rust services.

**Smallest fix.** In `client_bind`, before `SSL_set1_host`, add:
`SSL_set_hostflags(ssl, X509_CHECK_FLAG_NEVER_CHECK_SUBJECT | X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS);`

## F3 (Low): chunked-body wire overhead is not bounded by `max_body`

**Where.**
- `libraries/http1/src/h1_chunked.mkt:92-94`: `if line >= line_cap { return E_CHUNK_LINE_TOO_LONG; }` is the only bound on a size line, extensions and leading zeros included.
- `:48` and `:135` check decoded bytes against `max_body`.
- NOTES.md:102-108 describes both rules. NOTES.md:230-231 gives the service setting, chunk `max_line = 4096`.

**Reference.**
- RFC 9112 §7.1.1 says a recipient SHOULD limit chunk extensions, and is not obliged to accept them unbounded.
- Go CVE-2023-39326 is the same class: net/http now refuses a chunked body whose framing overhead is out of proportion to its data.
- actix-http 3.18.12 `src/h1/chunked.rs:129-137` skips extension bytes with no limit, so the Rust services are no better. This is hardening, not a regression from Rust.

**Impact.** With 1-byte chunks and 4 KiB of extension or leading zeros per chunk, a route with a 1 MiB body limit accepts about 4 GiB of wire bytes in one request, with CPU spent per byte. Behind an nginx front proxy with request buffering on, nginx re-frames the body and the exposure goes away. Without that, it is a cheap way to keep a worker busy.

**Reproduction.**
```sh
/opt/homebrew/bin/python3.12 /Users/takemiyamakoto/soramitsudev/makoto/libraries/REVIEW/protocols/http1/chunk_ext.py
```
This uses the library's own conformance binary (op 3, `max_body = 16`, chunk `max_line = 4096`):
```
15 one-byte chunks, each with a ~4 KiB extension:            wire 61310 bytes, decoded 15, 4087x, accepted
15 one-byte chunks, each size written with ~4 KiB of zeros:  wire 61295 bytes, decoded 15, 4086x, accepted
one data byte, then a last-chunk with a 3 KB extension:      wire  3012 bytes, decoded  1, accepted
3 amplified bodies accepted under max_body=16                (exit 1)
```

**Smallest fix.** Count size-line bytes, extensions and leading zeros together. Return `E_BODY_TOO_LARGE` when the running total exceeds `max(4096, decoded)`, or simply exceeds `max_body`, so wire bytes stay within about 2 × `max_body` plus a constant. Separately, limit leading zeros to a few digits, as Go does.

## F4 (Low, proof strength): the CORS contracts do not prove the allow-list property

**Where.** `libraries/http1/src/h1_cors.spec.mkt`:
- `:38-41` `cors_origin_allowed`: `ensures any_origin ==> result` and `!any_origin && result ==> s <= e && e <= data.len()`. Nothing ties `true` to the origin being on the list.
- `:51-67` `cors_preflight`: ensures only the result range, plus `count == 0 ==> NOT_PREFLIGHT`.
- `:72-75` `cors_actual`: ensures only `result < count` and `4 * result + 4 <= fields.len()`. Nothing says the echoed field is an Origin field, or that its value is allowed.

The doc comments promise "allowed ... when it equals an element of `origins` byte for byte". NOTES.md "What is proved" lists bearer_token, the field spans and the writers as weaker than they look. It does not list CORS.

**Reproduction.** `cors_contract_probe/src/main.mkt` copies the three `ensures` clauses verbatim and gives them wrong bodies:
- `cors_origin_allowed` returns `true` for every origin;
- `cors_preflight` approves every request that has a field;
- `cors_actual` echoes field 0 whatever it is.

```sh
cd /Users/takemiyamakoto/soramitsudev/makoto/libraries/REVIEW/protocols/cors_contract_probe
XDG_CACHE_HOME=$PWD/target/xdg-cache $K --package . check
#  proof replay accepted all 12 obligations (makoto-linear/4)
#  check passed: 4 functions, 0 spec functions, 0 lemmas, 0 examples
```
The real implementation is correct. `list_contains` at `h1_cors.mkt:27-68` does whole-element, byte-exact matching after trimming, and the conformance corpus has 101 CORS cases. So the security property holds only by testing, not by the proof. A later edit that, say, changes the matcher to a prefix match would still pass `check`. Only the two pinned examples and the corpus would catch it.

**Smallest fix.**
- Add a public spec `in_list(origins, data, s, e)` and the clause `ensures !any_origin ==> (result == in_list(origins, data@, s, e))` to `cors_origin_allowed`.
- In `cors_preflight`, require `result == CORS_PREFLIGHT_OK && !any_origin ==> in_list(...)` for the first Origin field.
- In `cors_actual`, require that the echoed index names an `origin` field whose value satisfies `in_list` or `any_origin`.

If the prover's branch limits block the full equivalence, the one-directional "allowed implies on the list" is enough for safety.

## F5 (Info, documented): memchr substring search is quadratic

`libraries/memchr/src/memchr.mkt:93-147` (`search_first` / `search_last`) compares the whole needle at every offset. NOTES.md states the cost. Measured on this machine (load about 370):

| haystack × needle (no match) | find | rfind |
|---|---|---|
| 64 KiB × 64 | 2 ms | 3 ms |
| 256 KiB × 256 | 664 ms | 740 ms |
| 1 MiB × 1 KiB | 19.3 s | 16.8 s |
| 1 MiB × 4 KiB | 61.6 s | 64.3 s |

**Where an attacker controls both inputs.** Nowhere today. No `Kamotsu.toml` under `makoto/libraries` or `niue-payments/niue-makoto` depends on `memchr`, apart from its own conformance package and `base64/target/probe`.

**Fix before first use on request data:** cap `needle.len()` (for example at 64) at the call site, or restore a linear search (Two-Way, or KMP using the reserved `scratch`) once the prover can carry its invariants.

Reproduction: `sh memchr_probe/measure.sh` (build: `cd memchr_probe && XDG_CACHE_HOME=$PWD/target/xdg-cache $K --package . build`).

---

## Examined and found sound

### http1 (request smuggling: priority 1)

`http1/smuggle.py` runs 84 hand-written cases through the library's conformance binary, op 3. The expectations were written independently of the library's `reference.py`. Result: **0 contradictions**.

| Case | Result |
|---|---|
| Content-Length forms: sign, list, hex, overflow, NBSP, VT, obs-fold, unequal duplicates | refused |
| Equal duplicate Content-Length (`3`, `03`) | accepted (nginx refuses duplicates first, so no desync) |
| Content-Length together with Transfer-Encoding | -24 |
| Transfer-Encoding twice | -22 |
| Transfer-Encoding lists and other codings | -23 |
| Transfer-Encoding in HTTP/1.0 | -22 |
| Bare LF | -4 |
| Bare CR | -5 |
| NUL and DEL | -6 |
| obs-fold | -11 |
| Space before the colon | -12 |
| Chunk-size overflow | -31 |
| Chunk size beyond the body budget | -25 |
| Trailing SP after a chunk size | -32 |
| Bad chunk delimiter | -33 |
| Last chunk without its final CRLF | need-more (no early completion) |
| Request-line variants | refused, consistent with the cases above |

Byte tables checked by hand:
- TCHAR and FIELD_BYTE (HTAB, SP, VCHAR, obs-text; DEL refused);
- TARGET_BYTE (`\ ^ \` { | } # " < >`, SP and non-ASCII refused).

Also read: the Host and keep-alive decisions, and first-Origin selection, which matches actix.

### h2 (priority 2; code reading of `conn.mkt`, `hpack.mkt`, `frame.mkt`, `flow.mkt`, `huffman.mkt`)

- CONTINUATION: must be on the same stream, at most 64 frames and a 16 KiB block (`MAX_CONTINUATIONS`, `BLOCK_CAP`).
- HPACK: decoded even for closed or refused streams, so the dynamic table stays in sync. Decode errors end the connection (COMPRESSION_ERROR or ENHANCE_YOUR_CALM).
- Frames on idle streams are connection errors.
- Padding: length checked.
- Windows: overflow-checked on both levels.
- Floods are bounded:
  - empty DATA frames (padded or not) and frames that report nothing go through `idle()` (`MAX_IDLE_FRAMES` 10,000 in a row);
  - PING acknowledgements are capped at 16 pending, PINGs at 4, RST_STREAMs at 8.
- Responses: pseudo-header order and duplicates are refused; a missing `:status`, `:status` 101, and an interim response with END_STREAM are refused.
- Two things are already documented gaps and are not counted here: a content-length that disagrees with the DATA received, and auto-released DATA.

### tokio (priority 3)

**Descriptor leaks.** Probe `tokio_probe/` with `fd_and_deadline.py`. Descriptors were counted with lsof while the probe was stopped with SIGSTOP. All logs are in `tokio_probe/`.
- 10,000 refused connects: 7 → 7 descriptors.
- 10,000 accepts with an expired deadline: 7 → 7.
- 1,500 failed TLS client handshakes against a plaintext server: 7 → 7. Each one costs about 0.27 s on this machine, so 10,000 does not fit the 10-minute job limit.
- Server side, `tls/fd_server.py`: 10,000 plaintext-garbage handshakes, then 2 silent connections held past the 10 s handshake deadline, then one valid mTLS client. The count stayed at 8 throughout (see `tls/fd_server.log`). The handle table closes the descriptor on every failure path that was read (`upgrade_failed`, and `mk_handle_save` on table-full).

**Deadlines** (each call given 2,000 ms):

| Call | Peer behaviour | Elapsed |
|---|---|---|
| `read` | silent | 2,024 ms |
| `read_exact(4096)` | sends 1 byte every 250 ms | 2,001 ms (the deadline covers the whole call, not each read) |
| `write_all(16 MiB)` | never reads | 2,009 ms |
| TLS client handshake | silent | 2,016 ms |
| TLS client handshake | sends a record header announcing 16 KiB, then 1 byte every 250 ms | 2,008 ms |

All returned kind TIMEOUT.

**Sync primitives.** Code reading of the semaphore, mpsc, flight and join set:
- no lost wake-up, because `task_park` keeps an unpark permit (`rt_sched.c:946-985`);
- a semaphore waiter that withdraws hands its grant back;
- the freshness rule in flight is correct.

`sync/repeat.sh` ran `tokio_sync_conformance` 30 times under load: **0 of 30 failed**, and every run reported `leaders=1`. A permit lost through a failed `task::spawn` is documented finding 9 and is not counted.

**TLS policy** (`tls/tls_review.py`, 39 cases). Everything except F1 and F2 behaves as required.

Client side:
- accepted: `localhost`, `127.0.0.1`, `::1`, and a chain through a proper intermediate;
- refused:
  - expired and not-yet-valid certificates; an unrelated CA;
  - an intermediate with CA:FALSE or with no basicConstraints; a CA:FALSE anchor;
  - a clientAuth-only leaf; a TLS 1.2 server;
  - an IP written as a DNS SAN; an IP present only in the CN;
  - `127.0.0.2`, `wrong.test`, `127.1`, and `*.example.test` against `a.b.example.test`;
  - an empty, garbage, corrupt or key-only roots file.

Server side:
- refused: no client certificate, an expired client certificate, a serverAuth-only client certificate, a CA:FALSE intermediate, a TLS 1.2 client, an unrelated CA, a garbage CLIENT_CA.

Also:
- TLS 1.3 is pinned on both sides (`tls_context`, `host_net.c:323-335`).
- `os_tls_connect` (unverified, for SoraNet) is not reachable from the tokio library.

### url (priority 5)

`url/url_probe.py` runs 28 parse cases and 7 origin pairs through the library's conformance binary. Result: 0 contradictions. The strict profile refuses every input where url 2.5.9 would repair or reinterpret:
- `127.1`, `0177.0.0.1`, `a.1`, `foo.0x10`, `1.2.3.4.5`;
- a trailing dot, `%` in the host, a backslash, a tab, an empty port;
- a zoned IPv6 address, `[::1]x`, port 65536.

Origins compare equal across default-port removal, case and IPv6 spelling, and differ across scheme and port.

`is_loopback` matches Rust `Ipv*Addr::is_loopback`: `::ffff:127.0.0.1` and `::127.0.0.1` are not loopback, and `127.255.255.255` is.

The `[::1]` WebAuthn bug in `backend/src/auth.rs:240` is already in the notes and is not counted.

### ipaddr, language_tags, chrono, percent_encoding

- **ipaddr.** Contracts read. The IPv4 spelling is proved in both directions. The class predicates match Rust std exactly (`is_loopback` is `::1` only). IPv6 group values are tested, not proved, and NOTES says so. 3.9 M differential inputs.
- **language_tags.** The q-value integer rule with its f32 exception table, and the header visibility check, both match actix. Contracts are structural and documented as such.
- **chrono.**
  - `parse_rfc3339` proves `secs == utc_secs(fields, offset)` for accepted strict input.
  - Year items are bounded (`year_item`, and `make_date` requires |year| ≤ 10^9 before the range check), so there is no truncating conversion.
  - The reject side is documented as tested only.
- **percent_encoding.** Exact functional contracts for the sets, `encode` and `decode`, matching Rust's `CONTROLS` (C0 and DEL) and `NON_ALPHANUMERIC`.

### Proof constructs (priority 4)

`grep` over the `src/` of all nine libraries found no `assume`, `axiom`, `partial fn`, `#[trusted]` or `ensures true`. The weak contracts that matter are F4 (CORS) and the ones NOTES already lists: http1 field spans and `bearer_token` completeness, ipaddr IPv6 group values, and chrono's reject side.

## Not examined, or only partly

- **Connect deadline with dropped SYNs.** On macOS, a SYN to a listener with a full accept queue gets a reset, so connect returns HOST in 45 ms instead of hanging. A real hang needs a SYN-dropping path, which is pf or a non-loopback host, and the rules exclude both. Unbounded name resolution is documented and not counted.
- **TLS post-handshake floods.** A peer that streams KeyUpdate or NewSessionTicket messages could keep `SSL_read_ex` inside OpenSSL past its deadline. Testing that needs a custom TLS 1.3 peer, which was not built.
- **TSan / ASan of the sync primitives.** Kamotsu refuses `--sanitize` for packages that depend on tokio (NOTES finding 16).
- **h2 runtime probes.** h2 was code reading only. The `h2/conformance/harness` driver was not used for floods.
- **memchr conformance against Rust memchr 2.8.** Needs a cargo build, which the rules forbid.
- **chrono and language_tags edge-case probes.** Not written. Reliance is on the libraries' own large differential corpora and on reading the code.

## Reproduction index

All paths are relative to `makoto/libraries/REVIEW/protocols/`.

| Path | Command | Covers |
|---|---|---|
| `http1/smuggle.py` | `python3.12 smuggle.py` | 84 framing and smuggling cases (exit 0) |
| `http1/chunk_ext.py` | `python3.12 chunk_ext.py` | F3 (exit 1 = reproduced) |
| `tls/make_pki.sh` | `sh make_pki.sh DIR` | throwaway PKI |
| `tls/tls_review.py` | `python3.12 tls_review.py DIR` | F1, F2, and the TLS policy matrix |
| `tls/fd_server.py` | `python3.12 fd_server.py DIR 10000` | server descriptor accounting |
| `tokio_probe/` | build with `XDG_CACHE_HOME=$PWD/target/xdg-cache $K --package . build`, then `python3.12 fd_and_deadline.py 10000 connects,accepts`, `... 1500 tlsfail`, `... 1 deadlines` | client descriptors and deadlines |
| `sync/repeat.sh` | `sh repeat.sh 30` | sync stress repeated |
| `url/url_probe.py` | `python3.12 url_probe.py` | url security-relevant parsing |
| `cors_contract_probe/` | `XDG_CACHE_HOME=$PWD/target/xdg-cache $K --package . check` | F4 |
| `memchr_probe/` | `$K --package . build`, then `sh measure.sh` | F5 |
