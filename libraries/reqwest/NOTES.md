# reqwest — outbound HTTP/1.1 client for the Niue Pay port

Status (2026-12-19, 11:46): `check` passes with nothing open; native tests
pass; the loopback matrix passes every case (123); the TLS upgrade, trust
rule and name check are tokio's `tls_client_handle` (see "Checks" at the end for the exact
commands and counts). Brief items done: one deadline per exchange, body
limit, no redirects unless set, keep-alive pool, mutual TLS, explicit trust
only, webpki name rules, named profiles for every Rust client.

This file describes the library, how each Rust client of the Niue
Pay services maps onto it, where it matches reqwest 0.12.28 / hyper 1.12 /
hyper-util 0.1.21 (the versions in the services' lockfiles), where it does
not, and what is still missing.

## API

Modules are prefixed `rq_` because module names are global in a linked
program.

| Module | What it holds |
| --- | --- |
| `rq_error` | `Kind` (Invalid, Connect, Tls, Timeout, Protocol, Limit, Io, Redirect, NoMemory), `RqError { kind, phase, status, sent }`, phase and status constants |
| `rq_bytes` | byte helpers (`contains_from`, `eq_ci`, `zeroed`, `copy_of`, `put`, `lower`) |
| `rq_tls` | `TlsConfig`, `tls_config(roots, cert_chain, key)`, `mtls_config` (identity required), `usable`; the name refusal statuses `E_NAME_MISMATCH`, `E_BAD_NAME` |
| `rq_request` | `Request` and its builder: `request(method, url)`, `field`, `bearer_auth`, `basic_auth`, `set_body`, `json`, `form`, `form_append`, `has_field`, `write_head` |
| `rq_response` | `Response`, `is_success`, `header_value` (first field), `single_header_value` (-3 when repeated) |
| `rq_redirect` | the redirect policy as pure functions: `action`, `resolve`, `cross_host`, `filter` |
| `rq_client` | `ClientConfig`, `default_config`, `config_ok`, `client(cfg, tls)`, `plain_client(cfg)` (http only), `Client::{clone, stats, close_idle}`, `send` |
| `rq_profiles` | one named `ClientConfig` per Rust reqwest client (`gateway_mtls`, `fi_http`, `fi_oauth`, `fi_torii_direct`, `fi_torii_blocking(t)`, `fi_cloudkit`, `fi_kyc_vault`, `fi_time_anchor`, `fi_enrollment`, `vault_audit`, `iroha_torii`) and the services' response caps |

A typical call:

```
let tls: TlsConfig = rq_tls::mtls_config(&ca_pem, &cert_pem, &key_pem)?;
let cfg: ClientConfig = rq_profiles::gateway_mtls();   // timeout 8 s, Policy::none()
let c: Client = rq_client::client(cfg, tls)?;
let mut req: Request = rq_request::request(b"POST", b"https://core.example/v1/x")?;
rq_request::bearer_auth(&mut req.fields, &token);
rq_request::json(&mut req.fields, &mut req.body, &json_bytes);
let mut out: Vec<u8> = rq_bytes::zeroed(rq_profiles::GATEWAY_CORE_RESPONSE_MAX);   // the body limit
let r: Response = rq_client::send(&c, &req, &mut out, deadline::NEVER)?;
// r.status, r.body_len (<= out.len()), rq_response::header_value(&r.head, &r.fields, r.field_count, b"content-type", &mut v)
```

### Requests

- `request(method, url)` parses the URL with `url::parse` (the strict
  profile: http/https only, no credentials, no IDNA) and checks the method is
  a token. Error kinds: `Invalid` with `E_METHOD` or `E_URL`.
- `field(fields, name, value)` appends `name: value\r\n` with the name in
  lower case (hyper writes lower-case names). Names must be tokens, values
  visible ASCII, SP or HTAB with no leading or trailing whitespace, at most
  `MAX_NAME` / `MAX_VALUE` bytes. Framing and connection fields (`host`,
  `content-length`, `transfer-encoding`, `connection`, `keep-alive`,
  `proxy-connection`, `te`, `trailer`, `upgrade`) are refused (`E_RESERVED`):
  the library writes them itself.
- `bearer_auth(fields, token)` = `authorization: Bearer <token>`;
  `basic_auth(fields, user, password)` = `authorization: Basic base64(user:password)`
  (reqwest's `basic_auth` with `Some(password)`).
- `set_body` (bytes), `json` (bytes the caller serialized; adds
  `content-type: application/json` only when absent, as reqwest's `json()`
  does, request.rs:447), `form` (adds
  `content-type: application/x-www-form-urlencoded` only when absent,
  request.rs:414-421), `form_append(body, name, value)` (the
  `form_urlencoded` serializer of the `url` library, pairs joined by `&`).
- `Request.timeout_ms` overrides the client's total timeout for this request
  (reqwest's `RequestBuilder::timeout`).

The request head written on the wire is: the request line with the URL's
path and query (never the fragment), the caller's fields in order, then
`accept: */*` when `accept_any` is set and the caller gave no `accept`
(reqwest's default header, client.rs:286, added only if absent), then
`host` (`host[:port]` exactly as in the URL; the port only when explicit),
then `content-length` when the body is not empty. No `user-agent` (reqwest
sends none by default). An empty body sends no `content-length`, as hyper
does for an empty body (proto/h1/role.rs:1343).

### Responses

`send(c, req, out, deadline_ms)` returns `Response { status, minor, head,
head_len, fields, field_count, body_len, redirects, reused, url }`. The body
is `out[0..body_len]`. `header_value(head, fields, count, name, out)` copies
the value of the single field `name` (case-insensitive) into `out` and
returns its length, -1 when absent, -2 when `out` is too small. `url` is the
final URL after redirects. `reused` says whether the last exchange ran on a
pooled connection. `is_success(status)` is 200..=299.

A body longer than `out` is a `Limit` error (`E_BODY_TOO_LARGE`, -25),
never a truncation. With Content-Length the check happens before any body
byte is read; chunked bodies are checked chunk by chunk; close-delimited
bodies are read into `out` and one more byte means over the limit.

### Errors

`RqError { kind, phase, status, sent }`. `phase` is where it failed
(`P_NONE` 0, `P_CONNECT` 1, `P_TLS` 2, `P_WRITE` 3, `P_HEAD` 4, `P_BODY` 5),
`status` a host errno (negative) or a library/codec code, `sent` whether any
request byte had been accepted by the host. Errors carry no URL, header or
body bytes, so they cannot leak a token. Kinds:

| Kind | When |
| --- | --- |
| Invalid | bad configuration (an empty trust list: `E_ROOTS` -81; identity: `E_IDENTITY` -82), URL, method or field before any I/O; an https request on a `plain_client` (`E_CONFIG` -99) |
| Connect | TCP connect failed (refused, unreachable, resolution) |
| Tls | handshake failed (name, CA, expiry, ALPN, protocol version: host status, -100 `EPROTO` on Darwin); tokio's webpki name check refused the certificate after the handshake (`E_NAME_MISMATCH` -85); or the server refused the client certificate (TLS 1.3 reports that at the first read: `-EPROTO`, -100 on Darwin, -71 on Linux) |
| Timeout | the exchange deadline passed, in any phase |
| Protocol | malformed or unsupported response (bad head, 101, CL+TE, early end of stream: `E_CLOSED` -90) |
| Limit | head over `max_head`, more than `max_fields` fields, a line over the limit, body over `out.len()` |
| Io | any other host failure (reset, broken pipe) |
| Redirect | too many redirects (`E_TOO_MANY_REDIRECTS` -93), unusable Location (`E_LOCATION` -94), https-only refusal (`E_SCHEME` -95) |
| NoMemory | allocation failed |

## Design

### One deadline per exchange

`send` computes `limit = earliest(deadline_ms, now + timeout)`, where
`timeout` is the request's `timeout_ms`, else the client's `timeout_ms` (0 =
none). Every host call of the exchange gets `limit` or an earlier deadline;
the private wrappers `io_recv`/`io_send` state it as a precondition
(`requires deadline <= limit`) which the checker proves at every call. The
connect phase (TCP plus TLS handshake) uses `earliest(limit, now +
connect_timeout_ms)` when a connect timeout is set, as reqwest's
`connect_timeout` bounds the connector. One deadline covers the whole
redirect chain, as reqwest's total `timeout` does.

Name resolution is not bounded by any deadline: `os_connect` resolves before
its timeout starts (host_net.c). See Gaps.

### Connections and the pool

tokio's `TcpStream`/`TlsStream` are linear values, and a container of linear
values can never be consumed (E0665), so they cannot be kept in a pool. The
library therefore works on raw handles: `os_connect`, then tokio's
`socket::tls_client_handle` for the TLS upgrade (which returns the same
handle, or closes it on any refusal), then `os_recv`, `os_send`,
`os_net_close`; it wraps each open handle in its own linear `Conn`. Every path of an exchange either closes the
`Conn` or gives it to `finish`, which returns it to the pool or closes it;
the linearity check proves this. Only the pool's slot vector holds raw
handles, behind a `Mutex`; taking a handle from the pool empties its slot
under the lock, so one handle is owned by one exchange at a time (the host
allows one blocking operation per handle; `-EBUSY` otherwise). It also needs
the count of bytes the host accepted before a failed send, which tokio's
`write_all` does not return: that count is the retry rule's input.

The pool (`PoolState`) is a fixed set of `pool_slots` slots (default 64),
each with a handle, the time it was returned and its origin key
(`scheme://host[:port]` exactly as serialized by `url`, compared byte for
byte, never hashed). At most `max_idle_per_origin` (default 32) idle
connections per origin; when every slot is taken the oldest idle connection
is evicted and closed. Checkout is LIFO (most recently returned first), like
hyper-util's pool. An idle connection older than `idle_timeout_ms` (default
90 000, reqwest's `pool_idle_timeout`) is closed at checkout.

Before reuse each idle connection is probed with a receive whose deadline has
already passed (the host tries the read before waiting): `-ETIMEDOUT` means
nothing pending, so the connection is alive and idle; end of stream, an error
or unsolicited bytes close it (`stale` counter) and the next idle connection
or a new one is used. hyper-util learns the same from its idle connection
task polling the socket; the probe gives the same answer synchronously.

A connection goes back to the pool only when the response allows
(`h1_framing::keep_alive`: HTTP/1.1 without `connection: close`, or 1.0 with
`keep-alive`), the body was framed by Content-Length, chunked coding or had
none, and no byte arrived beyond the message. Close-delimited responses,
redirect responses whose body was skipped, early responses and any error
close the connection.

### Retry rule

A request is sent again, once, on a new connection, only when it failed on a
reused connection before the host had accepted any of its bytes and the
deadline has not passed. Then no byte can have reached the server. This is
hyper-util's `retry_canceled_requests` (on by default, legacy/client.rs:1034):
it retries when the pooled connection was reused and the request was never
written (`ClientError::Canceled` with the request handed back,
legacy/client.rs:241-271). A request whose bytes may have reached the server
is never repeated, whatever the method: hyper-util does not retry those
either, and reqwest 0.12's own retry layer (retry.rs:192-200) fires only on
HTTP/2 GOAWAY/REFUSED_STREAM, which does not apply to HTTP/1.1. End of stream
before the response head on a reused connection is a `Protocol` error
(`E_CLOSED`, `sent = true`), as in hyper (`IncompleteMessage`).

### Writing and reading

The head and a body of up to 64 KiB go out in one send. A larger body is
sent in 64 KiB pieces; before each piece a probe read checks for an early
response. If the server answered (or closed) the library stops sending and
reads the response, so an early `413` is returned as a response, as hyper
does. If a send fails after some bytes were accepted, the library still
tries to read a response before reporting the write error.

The head is read into a buffer that starts at 16 KiB and doubles up to
`max_head` (417 792 bytes = hyper's 8192 + 4096 × 100 read buffer limit,
proto/h1/io.rs:23), parsed by `h1_response::parse_response_head` with at most
`max_fields` (100, hyper's limit, role.rs:31). Interim 1xx responses are
skipped (at most 8); `101` is a `Protocol` error (`E_INTERIM`), as hyper
treats an unrequested upgrade. The body is framed by
`h1_framing::response_body` (HEAD, 1xx, 204 and 304 have none; CL+TE is
refused; RFC 9112 §6.3) and read into the caller's buffer. Chunked bodies
are decoded in a 16 KiB window by `h1_chunked::chunked_decode` with the
remaining limit as its budget, so a chunk that cannot fit is refused when its
size line is read.

### TLS

`tls_config(roots, cert_chain, key)` (and `mtls_config`, which also refuses
an empty identity, for the gateway's two clients that always set one):

- Trust is always an explicit list. `roots` must hold at least one
  `CERTIFICATE` block; exactly those certificates are trusted (the host's
  `load_roots`). This is reqwest's
  `tls_built_in_root_certs(false).add_root_certificate(..)`. An empty or
  certificate-free bundle is refused (`Kind::Invalid`, `E_ROOTS` -81) before
  any connection, `exchange` refuses again before connecting
  (`rq_tls::usable`), and tokio's `tls_client_handle` refuses empty roots
  before any TLS host call, because the frozen host falls back to OpenSSL's
  default store on empty roots (REVIEW/protocols F1; host_net.c
  `mk_os_tls_client`). The earlier `TRUST_HOST` mode, which used that
  fallback on purpose, was removed on 2026-12-19.
- `plain_client(cfg)` is the client for plain-http URLs (Taira loopback
  endpoints, the vault's audit sink with `ALLOW_INSECURE_AUDIT_URL`): it has
  no roots, and every https request (a redirect to one included) is refused
  with `Kind::Invalid`, `E_CONFIG` (-99), before any connection.
- `cert_chain` and `key` (PEM, unencrypted, leaf first) are both empty or
  both present: the client certificate (reqwest's `identity`).
- Server name verification is always on: a DNS name is checked against the
  certificate's DNS SANs and sent as SNI; an IP literal is checked against IP
  SANs and no SNI is sent. It cannot be turned off (there is no
  `danger_accept_invalid_certs`).
- The upgrade is tokio's `socket::tls_client_handle` (since 2026-12-19,
  11:40), the body of tokio's own `TcpStream::tls_client` on a raw handle.
  So the trust rule (F1) and the webpki name rules (F2) are tokio's code: no
  TLS host call with empty roots; the host must be an IP literal or a DNS
  name valid under webpki's reference rules (`tls_names::host_kind`); after
  the handshake to a DNS name the leaf must carry a matching `dNSName`
  (`tls_names::leaf_dns_verdict`; never the CN, no partial wildcards). The
  host's OpenSSL alone would accept CN-only certificates and partial
  wildcards. A name refusal comes back from tokio as `HOST`, status 0, and
  reqwest reports it as `Kind::Tls`, phase `P_TLS`, `E_NAME_MISMATCH` (-85)
  (no finer reason is available any more: -84, -86 and -87 are gone). A
  failed handshake keeps the host status (for example -100, `EPROTO`), a
  timeout is `Kind::Timeout`. reqwest also refuses, before connecting, an
  https request on a client without roots (`E_CONFIG`, -99) and a host that
  `host_kind` calls invalid (`E_BAD_NAME`, -88: the `url` parser accepts
  `-a.localhost` and `a-.localhost`, which rustls refuses as server names);
  tokio would refuse both too, but only after the TCP connection.
- Ownership of the handle: `connect` wraps the handle from `os_connect` in
  its linear `Conn` before the upgrade. On `Ok` the wrapper becomes the TLS
  connection. On `Err` tokio has already closed the handle, and `connect`
  consumes the wrapper with `conn_closed_by_upgrade`, which closes nothing.
  Because `Conn` is linear, the checker refuses any later `conn_close` or
  `finish` (pooling) of that wrapper: probed on 2026-12-19 by adding a
  `conn_close(c)` after it (refused, E0650 "use of `c`, which was moved") and
  by leaving the wrapper unconsumed (refused, E0665); both probes were
  reverted. What the checker cannot see is which consuming function is
  called. The matrix shows the rest: after each kind of refused upgrade a
  second close answers -9 ("ownership:" cases), and a client whose pooled
  connection sits between refused handshakes reuses it twice with nothing
  stale ("pool: handshake failure ..." cases).
- TLS 1.3 only: the host pins minimum and maximum to TLS 1.3. ALPN offers
  `http/1.1`.

### What reqwest takes from tokio and what stays here

Taken from tokio (2026-12-19), in two steps:
1. The name rules: the former `rq_names` module and its contracts were
   deleted; reqwest called `tls_names::leaf_dns_verdict` and `host_kind`.
2. The whole upgrade: `socket::tls_client_handle`, which the tokio lane
   added at reqwest's request (no std collection can hold tokio's linear
   `TlsStream`, E0665, so the pool keeps raw handles). Deleted from reqwest
   with it: its own `os_tls_client` call, the leaf read (`os_tls_peer_der`
   into a 64 KiB buffer), `peer_san_status`, `name_status`, the
   `ConnInfo.san_ok` flag, the `dns` parameter of `connect` and `obtain`,
   the roots check inside `connect`, and the status codes -84, -86, -87.

Still here, and why:
- `tls_names::host_kind` called in `exchange` and `rq_tls::usable` checked
  there, so that those two refusals happen before any TCP connection (the
  matrix asserts "no connection made"). They call tokio's function and
  reqwest's configuration check; they are not a second copy of a rule.
- `rq_tls`'s configuration-time checks (a `CERTIFICATE` block in the roots,
  an unencrypted key, size limits), which are stricter than tokio's
  non-empty test and run once per client.
- The leaf buffer limit is now tokio's: `peer_names` reads at most 16 KiB of
  DER and refuses a larger leaf (`HOST`, -ENOBUFS). reqwest's own was 64 KiB,
  closer to rustls (64 KiB handshake messages). Real leaf certificates are a
  few KiB; noted for the tokio lane, not changed.

### Comparison of `rq_names` with tokio's `tls_names` (2026-12-19)

Before the switch, every name case was run through both implementations
(the conformance driver had a mode for each) and through a Python
transcription of webpki (`conformance/matrix.py` at revision 924fb0a69, now
`tokio/conformance/peer/src/names.mkt`):
- `dns_id_matches`: 36 labelled pairs, 17,800 random pairs (seed 20261219)
  and 60,000 random pairs with labels up to 64 bytes, names near 253 bytes,
  trailing dots and mixed case (seed 4242): 0 disagreements between the two,
  0 between either and the model.
- `leaf_dns_verdict` against `san_dns_verdict`: 62 DER cases (26 openssl
  certificates and hosts, 17 synthetic, 19 more edge cases). Accept/refuse
  agreed on 60. The status differed only in naming: tokio refuses an invalid
  reference (`localhost..`, `.localhost`, `a.123`, an IP literal, empty)
  with `E_BAD_REFERENCE` before reading the DER, where `rq_names` reported
  mismatch, no SAN or malformed DER; both refuse.
- The 2 disagreements, both a malformed `GeneralName` after a matching
  `dNSName` (bad length; non-minimal length): `rq_names` accepted, tokio
  refuses with `E_CERT_MALFORMED`. **rq_names matched rustls-webpki**, whose
  `verify_dns_names` stops at the first match and never reads the rest.
  tokio's spec documents this as deliberately stricter
  (`tls_names.spec.mkt`, lines 27-28). I did not keep a reqwest check for
  this case: it would only make reqwest accept certificates that tokio
  refuses, i.e. widen acceptance relative to the port's one rule, for DER
  that no CA issues. Coordinator: if exact webpki parity is wanted here, the
  change belongs in tokio (stop at the first match), not in a second walker.
  The matrix pins tokio's behaviour ("malformed GeneralName after the
  match", expects -3).
- Trailing dots: tokio accepts an absolute reference (`localhost.` against
  `DNS:localhost`), as webpki does, and refuses a presented name ending in a
  dot (`DNS:localhost.`), as webpki does. In reqwest a trailing-dot host
  never reaches TLS: the `url` parser refuses `https://localhost./` (-98),
  where reqwest/rustls accept it (a `url` lane difference, recorded here).

How the public endpoints get their roots. The Rust services use reqwest's
`rustls-tls` feature, which trusts the bundled webpki-roots (Mozilla's CA
list). The Iroha SDK is built by niue-core and niue-fi-core with only the
`tls-rustls-native-roots` feature, so its `configure_blocking_client`
(iroha/crates/iroha/src/http/tls.rs) leaves reqwest 0.13's default, the
platform verifier: the OS trust store. For Torii the closest equivalent is
the deployment's system bundle file read at start-up (for example Debian's
`/etc/ssl/certs/ca-certificates.crt`), or the operator's own CA if Torii
uses one; owner decision. With this library a service passes a bundle: a pinned copy of
Mozilla's list shipped with the service (closest to webpki-roots, independent
of the host image), only the roots the provider documents, or a distribution
bundle file it reads at start-up. Recommendation for the owner: a pinned
bundle for Google (`www.googleapis.com`), Apple (`appleid.apple.com`,
`api.apple-cloudkit.com`) and Twilio (`comms.twilio.com`). The real endpoints
were not exercised (no network); whether each still accepts TLS 1.3 was not
verified here.

## Service client configurations and their mapping

All four service lockfiles pin reqwest 0.12.28 (hyper 1.12.0). h2 is
compiled only into Core and FI Core; the gateway and the vault are
HTTP/1.1 only. Clients without `.proxy()`/`.no_proxy()` honour
`HTTP_PROXY`/`HTTPS_PROXY`/`NO_PROXY` (reqwest's system proxy default); this
library has no proxy support (Gaps). "FI" is niue-fi-core/backend, "GW"
niue-core/operator-gateway, "VAULT" niue-fi-core/kyc-vault.

| # | Client (source) | Builder settings | Requests | Profile; mapping |
| --- | --- | --- | --- | --- |
| 1 | GW email delivery (GW src/config.rs:234, `mtls_client` 366-394) | `identity`, `tls_built_in_root_certs(false)`, `add_root_certificate(CA from GATEWAY_DELIVERY_SERVER_CA_PEM_FILE)`, `redirect(Policy::none())`, `timeout(8s)`, `.no_proxy()` only for public_test | POST `GATEWAY_OTP_DELIVERY_URL` (https, config.rs:275-287), only `is_success`, body not read (main.rs:235-242) | `gateway_mtls()` + `mtls_config`; CA file, client cert/key, `timeout_ms 8000`, `redirect_limit 0`; body limit 0 is enough (a larger body is a `Limit` error: use a small limit such as 64 KiB and ignore the body) |
| 2 | GW Core proxy (config.rs:235, same builder) | as 1 | method mirrors the inbound request: PUT /v1/niue/retail-limit-policy, GET /v1/audit/events, GET /v1/metrics on `core_origin` (main.rs:558-642); request body ≤ 8192; passes authorization, x-request-id, x-correlation-id, idempotency-key; content-type only for a non-empty body; response capped at 2 MiB (`2<<20`) else 502; status and content-type passed back | `gateway_mtls()` + `mtls_config`; as 1, `out` of 2 MiB; `Limit` → 502 |
| 3 | FI `state.http` (FI src/main.rs:7610) | `timeout(10s)`, default redirect policy (follows up to 10) | Twilio POST `https://comms.twilio.com/v1/Emails`, `basic_auth(SID, Some(secret))`, json body, only `is_success`; Core retail-limit policy GET with `bearer_auth(workload JWT)`, accept json, x-request-id, body read with `text()`/`json()` unbounded (base URL https only in release, config.rs:721-755) | `fi_http()`; `timeout_ms 10000`, `redirect_limit 10`; `basic_auth`, `json`, `bearer_auth`; the caller must choose a body limit (reqwest had none) |
| 4 | FI `oauth_http` (main.rs:7614) | `connect_timeout(2s)`, `timeout(4s)`, `redirect(Policy::none())` | Google JWKS GET `https://www.googleapis.com/oauth2/v3/certs`, Apple JWKS GET `https://appleid.apple.com/auth/keys` (is_success, content_length and stream capped at 256 KiB); Apple token POST `https://appleid.apple.com/auth/token` (form, `text()` unbounded); Apple revoke is dead code; a semaphore of 32 (`try_acquire` → 429) | `fi_oauth()`; `connect_timeout_ms 2000`, `timeout_ms 4000`, `redirect_limit 0`, `out` 256 KiB; `form_append` + `form`; tokio semaphore `try_acquire` |
| 5 | FI `internal_torii_http` (main.rs:3392 `build_direct_http_client`) | `timeout(10s)`, `.proxy(custom None)` (no proxy), default redirect policy | GETs read with `.bytes()` unbounded; owner POSTs capped at 1 MiB; signed `X-Iroha-*` fields; UAID poll every 500 ms for 30 s | `fi_torii_direct()`; `timeout_ms 10000`, `redirect_limit 10`; caller-chosen limit (1 MiB for the POSTs) |
| 6 | FI blocking Torii (iroha_client.rs:1646-1665) | `reqwest::blocking`, `timeout(IROHA_TORII_REQUEST_TIMEOUT_MS, default 8000)`, `default_headers(x-api-token)`, `redirect(none)`, `proxy(none)` | GET /v1/contracts/state; 404 → None; body capped at 1 MiB | `fi_torii_blocking(t)`; `timeout_ms` from the env value, `redirect_limit 0`, `field(x-api-token)` per request, `out` 1 MiB; `send` is already blocking |
| 7 | FI CloudKit (main.rs:1272) | `timeout(10s)`, default redirect policy | POST `https://api.apple-cloudkit.com/database/1/...` with signature fields; `text()` unbounded | `fi_cloudkit()`; `timeout_ms 10000`, `redirect_limit 10`; caller-chosen limit |
| 8 | FI → KYC vault (kyc.rs:341) | `reqwest::Client::new()` per call, per-request `timeout(KYC_VAULT_LOOKUP_TIMEOUT_MS, default 3000)`, default redirect policy | GET `{KYC_VAULT_API_BASE_URL}/v1/kyc/submissions/me` with bearer; 404 → None; `json()` unbounded; Taira pins `http://127.0.0.1:19120` | `fi_kyc_vault()` (`plain_client` for Taira's http URL); one long-lived client (reqwest made one per call, so no reuse there), `Request.timeout_ms 3000`, `redirect_limit 10` |
| 9 | FI → Core time anchor (routes_kagemusha_time_anchor.rs:225-239) | `redirect(none)`, `retry(never())`, `connect_timeout(500ms)`, `timeout(2s)` | POST, body ≤ `TIME_ANCHOR_REQUEST_MAX` (256, niue-core kagemusha_time_anchor.rs); response cap 8192; exactly one `content-type: application/json`; a closed set of non-200 codes; `is_timeout` → 504; https origin required | `fi_time_anchor()`; `connect_timeout_ms 500`, `timeout_ms 2000`, `redirect_limit 0`, `out` 8192; `Kind::Timeout` → 504; content-type via `single_header_value` (-1 absent, -3 repeated) |
| 10 | FI → Core enrollment (routes_kagemusha_issuer.rs:298-311) | `redirect(none)`, `connect_timeout(2s)`, `timeout(10s)` | POST; response cap 349 656 bytes | `fi_enrollment()`; `connect_timeout_ms 2000`, `timeout_ms 10000`, `redirect_limit 0`, `out` 349 656 |
| 11 | VAULT audit (kyc-vault src/audit.rs:101-106) | `connect_timeout(5s)`, `timeout(20s)`, `redirect(none)` | POST `{AUDIT_API_BASE_URL}/v1/audit/events` with bearer, idempotency-key, x-request-id; only `is_success`; https, or http with `ALLOW_INSECURE_AUDIT_URL` (Taira uses `http://127.0.0.1:19110`) | `vault_audit()` (`plain_client` for the http audit URL); `connect_timeout_ms 5000`, `timeout_ms 20000`, `redirect_limit 0` |
| 12 | Iroha SDK (iroha/crates/iroha/src/http_default.rs `base_blocking_http_client_builder`, line 752 in the checkout read on 2026-12-19) | `redirect(none)`, `retry(never())`, `connect_timeout(10s)`, `timeout(60s)`, per-call `timeout(..)` from the SDK's configuration, response cap 64 MiB (`DEFAULT_MAX_RESPONSE_BYTES`), OS trust store (platform verifier: the services enable only `tls-rustls-native-roots`, so `http/tls.rs` `configure_blocking_client` changes nothing), HTTP/1.1 | Torii calls with `x-dataspace-id`, `x-api-token` | `iroha_torii()`; `connect_timeout_ms 10000`, `timeout_ms 60000`, per-call `Request.timeout_ms`, `redirect_limit 0`, `out` `IROHA_RESPONSE_MAX`, pass the system bundle file or Torii's CA explicitly (no host-store fallback) |

Core (niue-core) has no reqwest client of its own outside `src/bin`.

Clients 3, 5, 7 and 8 follow redirects (reqwest's default
`Policy::limited(10)`), so the library implements that policy and their
profiles set `redirect_limit` 10; every other client uses `Policy::none()`
(`redirect_limit 0`), which is also `default_config()`'s value: the library
follows no redirect unless a service asks for it.

Response size: reqwest's `text()`, `json()` and `bytes()` are unbounded
(clients 3, 5, 7, 8 and the Apple token call of 4). This library always
needs a limit; the port must choose one for each (a finding for the owner).

## Behaviour matched to reqwest / hyper

| Behaviour | reqwest/hyper source | Here |
| --- | --- | --- |
| `Policy::limited(10)` (reqwest's default): the 11th redirect is an error | reqwest-0.12.28/src/redirect.rs:135-140, 161 | `redirect_limit 10` in the profiles of clients 3, 5, 7, 8; `E_TOO_MANY_REDIRECTS` |
| Followed statuses 301, 302, 303, 307, 308; Location missing → the 3xx is returned | tower-http-0.6.11/src/follow_redirect/mod.rs:273-307 | `rq_redirect::action`, `exchange_on` |
| 301/302 after POST → GET, body and payload fields dropped; 303 → GET unless HEAD, body dropped; 307/308 keep method and body | mod.rs:263-290 | `action` → KEEP/TO_GET/NO_BODY, `filter(drop_payload)` |
| Cross-host hop (host or port_or_known_default differ) drops authorization, cookie, cookie2, proxy-authorization, www-authenticate | redirect.rs:239-251 | `cross_host`, `filter(drop_sensitive)` |
| Referer = previous URL without fragment, not on https → http | redirect.rs:293-303, client.rs:312 (on by default) | `ClientConfig.referer` |
| Non-http(s) Location is an error; https_only refuses http | redirect.rs:318-327 | `E_LOCATION`, `E_SCHEME` |
| `accept: */*` added when absent; no user-agent | client.rs:286, 2593 | `accept_any` |
| `json()`/`form()` set content-type only when absent | request.rs:414-421, 447 | `typed_body` |
| No content-length for an empty body | hyper-1.12.0/src/proto/h1/role.rs:1343 | `write_head` |
| Head limits 417 792 bytes, 100 fields | hyper io.rs:23, role.rs:31 | `DEFAULT_MAX_HEAD`, `DEFAULT_MAX_FIELDS` |
| 1xx skipped, 101 refused for a request that did not ask to upgrade | hyper role.rs:400-412 | `read_head` |
| Total timeout covers connect to the end of the body and all redirects; connect_timeout covers TCP+TLS | reqwest client.rs (`timeout`, `connect_timeout`) | one `limit` per `send`; connect deadline |
| Retry only when the request was never written on a reused connection | hyper-util-0.1.21/src/client/legacy/client.rs:241-271, 1034 | the retry rule above |
| Pool idle timeout 90 s; LIFO reuse | hyper-util pool | `idle_timeout_ms`, `take_locked` |
| Lower-case field names on the wire | hyper (HeaderName) | `field` |
| Server names: DNS SANs only, never the CN; wildcard only as the whole first label | rustls-webpki `subject_name/dns_name.rs` | tokio `tls_names::leaf_dns_verdict`, called in `connect` after the host handshake |
| Malformed responses refused: bad status line, version, field name, obs-fold, NUL in a value, bad or conflicting Content-Length, bad chunk size or chunk CRLF | hyper/httparse | `h1_response`, `h1_framing`, `h1_chunked` (matrix "malformed response" cases) |

## Differences and why

1. **Sensitive fields stay dropped after a cross-host hop.** reqwest decides
   per hop by comparing the next URL with the immediately previous one, and
   tower-http rebuilds each hop's fields from the original request
   (follow_redirect/mod.rs:327 `*req.headers_mut() = this.headers.clone()`,
   then `remove_sensitive_headers` on the copy only). So a chain A → B → B
   (B on another host than A) sends the `authorization` meant for A to B on
   the third request: a credential leak in reqwest 0.12.28. This library
   filters the current hop's fields, so once dropped they stay dropped. The
   conformance case "redirect: cross-host hop drops authorization and
   cookie, sticky for later hops" shows it. Owner: this matters for clients
   3, 5, 7 and 8, which follow redirects with bearer, basic or signature
   fields.
2. **Location forms.** Accepted: absolute `http`/`https` URLs, network-path
   `//host/path`, absolute-path `/path?query`. Refused with `E_LOCATION`:
   relative paths (`a/b`, `../a`), query-only and fragment-only references,
   and anything the strict `url` parser refuses. reqwest joins every RFC 3986
   reference (`Url::join`) and returns the 3xx response when the Location
   cannot be parsed. The `url` library has no reference resolution and dot
   segments are refused by its strict profile.
3. **Response bodies always have a limit.** reqwest's `text()`/`json()`/
   `bytes()` read without bound.
4. **Header values are stricter.** `field` refuses obs-text (bytes ≥ 0x80)
   and leading/trailing whitespace; reqwest's `HeaderValue` accepts
   obs-text.
5. **No proxy.** reqwest honours `HTTP(S)_PROXY` for clients that did not
   call `.no_proxy()`/`.proxy(..)`. Not implemented; connections are direct.
6. **TLS 1.3 only** (the host pins it). reqwest with rustls accepts TLS 1.2.
7. **`Policy::limited(0)` is not representable**: `redirect_limit 0` means
   `Policy::none()` (the 3xx is returned); reqwest's `limited(0)` errors on
   the first redirect. No service uses `limited(0)`.
8. **Grouped fields.** reqwest's `HeaderMap` writes repeated names grouped
   at the first occurrence; here fields go out in the order added.
9. **Bounded pool**: 32 idle per origin, 64 in all, by default (reqwest:
   unbounded).
10. **No `tcp_nodelay`**: the host's `socket_setup` does not set
    `TCP_NODELAY` and there is no host operation for it (reqwest sets it by
    default). Writing head and small bodies in one send keeps the Nagle
    delay out of the common request path.
11. **CL+TE responses are refused** (RFC 9112 §6.3 allows a client to
    process them with TE winning; hyper accepts and ignores CL). Refusing is
    the stricter, smuggling-safe choice of `h1_framing`.
12. **Errors are a small enum** instead of reqwest's error chains; the
    phase and host status are kept, URLs are not.
13. **No redirects by default.** `default_config()` has `redirect_limit` 0
    (`Policy::none()`); reqwest's default is `Policy::limited(10)`. The
    profiles of the four clients that kept reqwest's default set 10
    explicitly, so the services' behaviour is unchanged; a new client follows
    nothing unless it asks.
14. **No host trust store.** Trust is always an explicit PEM list (see TLS).
    reqwest can use built-in roots; the services' clients pinned a CA
    (gateway), used the bundled Mozilla list (FI, vault), or the OS store
    (the Iroha SDK); each now passes a bundle it ships or reads.
15. **Bare-LF line endings and non-chunked Transfer-Encoding are refused.**
    httparse accepts `\n` alone as a line end in a response, and hyper reads
    a response whose Transfer-Encoding does not end in `chunked` until the
    connection closes. `h1_response`/`h1_framing` refuse both
    (`Kind::Protocol`, phase 4). Neither occurs with the services' peers.
16. **A timeout of 0 means none.** `timeout_ms` 0 disables the total
    timeout here; reqwest's `timeout(Duration::from_millis(0))` makes every
    request time out at once. The FI reads `IROHA_TORII_REQUEST_TIMEOUT_MS`
    with `env_duration_millis` (iroha_client.rs:561, 1639), which accepts 0,
    so `fi_torii_blocking(0)` would wait without a bound where the Rust
    service failed every Torii call. The service should refuse 0 at start-up
    (owner decision 6).
17. **Leaf DER walk is strict** (tokio's `leaf_dns_verdict`). It refuses
    non-minimal DER lengths, high tag numbers, a SAN value that is not one
    SEQUENCE, a certificate with two SAN extensions (as webpki), and a
    malformed entry even after a matching one (webpki stops at the first
    match). All are reported as `E_NAME_MISMATCH`. Everything else about the
    certificate is left to OpenSSL.

## Gaps

- **TLS 1.2 endpoints cannot be reached.** The conformance run shows an
  `openssl s_server -tls1_2` endpoint refused with `Kind::Tls`. Whether
  Google, Apple, CloudKit, Twilio and the operator endpoints all offer TLS
  1.3 was not verified (no network access in this lane).
- **DNS resolution is not bounded** by the deadline (`os_connect` resolves
  first; its timeout bounds connect attempts only). A slow resolver can hold
  `send` past the deadline. Needs a host change.
- **No proxy support**, **no HTTP/2**, **no TCP_NODELAY** (above).
- **No response decompression** (reqwest's gzip/brotli features are not
  enabled by the services either; nothing to match).
- **Write-retry path.** The "failed before any byte was accepted on a
  reused connection" retry was not triggered by any loopback case: the
  checkout probe catches every closed idle connection first. It is covered
  by the code path and the counters only.
- **The connect-timeout cases are macOS-specific**: they dial 127.0.0.2,
  which macOS routes to `lo0` without answering. On Linux all of 127/8 is
  local, so those three cases would see a refusal and fail.
- **Body limits for unbounded Rust reads are not chosen.** Where the Rust
  client reads with `text()`, `json()` or `bytes()` (Twilio and the Core
  policy read on `fi_http`, CloudKit, the KYC vault lookup, Torii GETs, the
  Apple token exchange), the service must pick the size of `out`. Owner
  decision; candidates: the gateway's 2 MiB for Core JSON, 1 MiB like the
  other Torii reads, `OAUTH_JWKS_MAX_BYTES` for the Apple token.
- **The client key is not wiped** from memory when the client goes away
  (no destructors in Makoto 0.2).

## What is proved (`check`, makoto-linear/4, nothing open)

- Memory safety, arithmetic safety and termination of every function.
- `send`: `out.len()` is unchanged and `Ok(r) ==> r.body_len <= out.len()`,
  so a body never exceeds the caller's buffer (a longer body is a `Limit`
  error); a detached client fails with `Kind::Invalid`.
- One deadline: every socket call of an exchange (`io_recv`, `io_send`,
  `connect`) carries the precondition `deadline <= limit`, proved at every
  call site, where `limit` is the earliest of the caller's deadline and the
  request's or client's timeout.
- Connections are linear: on every path an exchange closes its connection or
  returns it to the pool.
- `tls_config`: empty roots give `Err(Invalid, E_ROOTS)`; `Ok` implies
  non-empty roots and chain/key both present or both absent. `mtls_config`:
  `Ok` implies a chain and a key. `usable(t) ==> t.roots.len() > 0`, and
  `connect` checks it before every handshake.
- `connect` (private; every connection an exchange uses comes from it or
  from the pool it fills), proved from tokio's `tls_client_handle`
  contract, not from reqwest code: `Ok(c)` implies `c.info.tls == is_tls`
  and `!c.info.reused`; `is_tls && is_ok(result) ==> tls.roots.len() > 0`
  (no TLS connection without an explicit trust list, so never the host's
  default store; from tokio's `is_ok(result) ==> roots.len() > 0`, since
  `connect` no longer checks the roots itself); and `is_tls && is_ok(result)
  ==> 1 <= host.len() && host.len() <= 253` (from tokio's host clause).
  `upgrade_error` proves how tokio's refusals map (a name refusal, `HOST`
  status 0, is `Kind::Tls` with `E_NAME_MISMATCH`; `INVALID` is
  `Kind::Invalid`; `TIMEOUT` is `Kind::Timeout`).
- Dropped clauses. `is_tls && dns ==> c.info.san_ok` ("a TLS connection to
  a DNS name passed the name check") is gone with `san_ok`: tokio's contract
  cannot state it (specs cannot call the executable `host_kind` or
  `leaf_dns_verdict`, E0601, tokio NOTES "tls_client_handle"), so it now
  holds by the order of tokio's code and is tested (CN-only, partial
  wildcard, trailing-dot certificate, 1,500 refusals in a row, the
  "ownership:" and "pool: handshake failure" cases), not proved. The
  clause `Ok(c) => !is_tls || c.info.handle > 0` was tried and left open
  (the prover does not carry tokio's `Ok(h) => h == handle && h > 0` into
  the bound value; K0207), so it was removed rather than left open. The
  name rules themselves remain tokio's contracts:
  `tls_names::dns_id_matches` proves that a match never comes from a `*`
  other than a whole first label. Two clauses of the deleted `rq_names`
  contracts have no counterpart in tokio's (a reference containing `*`
  never matches; DER under 2 bytes is malformed); both hold by testing.
- The field and body builders of `rq_request` leave their outputs
  unchanged when they fail; `header_value`/`single_header_value` return at
  most `out.len()` and leave `out` unchanged on failure;
  `rq_redirect::action`: 307/308 keep the method, 303 never does, and the
  remaining statuses' outcomes are bounded by the contract (the full
  tower-http table is tested by the matrix, not proved).
- `default_config` and every `rq_profiles` function: the exact value of each
  field.

Tested, not proved: the bytes of the request head, the response codecs'
verdicts, name matching against webpki (tokio's functions: 20,000 and 60,000
random pairs and 39 labelled pairs against a Python transcription of webpki,
0 differences; 37 synthetic and 20 openssl DER cases), pool reuse,
LIFO order and idle expiry, the retry rule's refusal to repeat a sent
request.

## Decisions for the owner

1. Body limits for the Rust reads that had none (`text()`, `json()`,
   `bytes()`): see Gaps.
2. Done 2026-12-19: reqwest calls tokio's `tls_names`; `rq_names` is gone.
   Open: the tokio request for a raw-handle TLS client (see "What reqwest
   takes from tokio"), and whether tokio should stop at the first matching
   SAN entry like webpki (the one disagreement found).
3. The trust bundle each public endpoint ships with (a pinned Mozilla list,
   or only the provider's documented roots), the bundle for Torii (the Rust
   SDK used the OS store), and whether Google, Apple,
   CloudKit and Twilio all still accept TLS 1.3 (the host refuses TLS 1.2).
4. Difference 1 (sensitive fields stay dropped after a cross-host redirect)
   is safer than reqwest 0.12.28, which leaks them on a later same-host hop;
   confirm it is wanted.
5. No proxy support: clients 1 to 4 and 7 to 11 honoured `HTTP(S)_PROXY` in
   Rust (only the gateway's public_test mode and the Torii clients opted
   out). Confirm no deployment relies on a proxy.
6. `IROHA_TORII_REQUEST_TIMEOUT_MS=0` (difference 16): refuse at start-up,
   or keep the Rust behaviour (every Torii call fails at once).
7. HTTP/2: niue-core and the FI backend build reqwest with `http2`, so Rust
   negotiated h2 by ALPN with servers that offer it; this library speaks
   HTTP/1.1 only. Confirm every peer (Google, Apple, CloudKit, Twilio,
   Torii, Core) still serves HTTP/1.1.

## Checker limits met

- A container of linear values cannot be consumed (E0665), so pooled
  connections are raw handles inside the pool and a linear `Conn` outside.
- `with_lock` takes only a closure over a `&Shared<Mutex<T>>` parameter of a
  helper function (E0207 on an in-place match binding).
- A `match` followed by a tail `-1` parses as a subtraction (E0503); use
  `return -1;`.
- After `vec_extend_from_slice` the length/capacity facts are lost; every
  append is guarded by a capacity check.
- `old` is a keyword (it cannot name a local).
- A reference parameter is passed on as `&x` even when `x` is already a
  reference (E0504).
- Examples of functions over values holding `Shared<Mutex<_>>` can only use
  `None` for those fields, so `Client` examples use the detached client.
- `kamotsu test` aborts when an example reaches a net host operation
  (K0507), so socket behaviour is tested by the conformance binary.

## Checks

### Conformance run

```sh
BIN=target/toolchain sh libraries/reqwest/conformance/run.sh [NAME_PART...]
```

The script builds its programs and runs 125 cases, one driver process for each
request or sequence of requests. 123 of them come from the Python driver
`matrix.py` of revision 924fb0a69. In the other two the server answers with 408
before it reads the request.

- `conformance/client`, the driver, prints the outcome of its requests and
  the counters of the pool.
- `conformance/peer`, the server, is written with the standard library alone.
  The path of a request chooses the answer, valid or broken. A second port
  tells the script what the server has seen.

- `conformance/bounded` runs the case "callers bounded by tokio's semaphore". Its
  tasks hold a `Slot` of a JoinSet and a `Permit`. The self-hosted compiler
  refuses both outside the module that declares them, so the script does not
  build it and says that 1 case did not run. `BOUNDED=PROGRAM` names a build by
  the native `kamotsu` and runs all 125.

`CHECKED=1` checks contracts while the driver runs. `SANITIZE=1` adds the
address and undefined behavior sanitizers. `PROGRAMS` names a directory with
earlier builds of `client`, `peer` and `names`. The script needs `openssl`,
`node` and `python3`. It refuses to start without one of them.

Three peers stay in their own language: `openssl s_server`, `node_server.js`
(Node's `https`) and `python_server.py` (Python's `http.server` over `ssl`). They
are HTTP and TLS implementations that share no code with Makoto, so they show
that the client works with servers that nobody wrote for this test.

The name cases come from `tokio/conformance/peer`, run as `reqwest
DIRECTORY`. It has its own reading of webpki's rules and of DER, ported from
the Python model `webpki_match` in the same `matrix.py`. The random pairs
repeat Python's generator with the seeds 20261219 and 4242. The script checks
the SHA-256 of the files that it writes:

| File | SHA-256 |
| --- | --- |
| `pairs` (20,000) | `63e005066f740de3562c2de51fa6db2b3bc15b5c637d9bc79a6cf7daa525ecdc` |
| `pairs.want` | `d284f34805411466a2effa22d0c3eae357b7b621e9985e75ca87cf2792a95b1b` |
| `long` (60,000) | `0fb9f9786486e67eec54a4818b431c2cfd550817b30fff2391fb5b99561ed90f` |
| `long.want` | `65d821412c99d522568d9748e4a7dbd4c982a8f6418ac00e68e06c6bf27010fb` |

Three refusals have a status that depends on the client's build. `matrix.py` knew
the first column. `run.sh` prints the statuses that it expects and accepts no
other.

| Refusal | Native `kamotsu` build | Self-hosted build |
| --- | --- | --- |
| certificate without a SAN, partial wildcard | -85, tokio's name check after the handshake | -100 (`EPROTO`, -71 on Linux), OpenSSL in the handshake |
| the name `localhost.` in `tls_client_handle` | -100 with OpenSSL 3 | -100 with OpenSSL 3, -22 with OpenSSL 4 |

`LINKED_OPENSSL` names the command of the OpenSSL that the client is linked with.
The default is the one that `pkg-config` finds. `NATIVE=1` says that `PROGRAMS`
holds a native build. It needs `LINKED_OPENSSL` too.

#### Refused client certificates

The two "mtls:" refusals can fail because of the library, more often on a busy
machine. `run.sh` then prints a line that names this section and exits 1. In TLS
1.3 the server judges the client certificate after the client has finished its
handshake. If the server closes the connection before the client writes its
request, the write fails with -32 (`EPIPE`) and the library reports `Io`. If the
write comes first, the library reads the alert and reports `Tls`. `matrix.py`
fails the same way with its Python server. The self-hosted runtime reads nothing
more from a connection after a failed write, so the library would have to look
for the alert before it writes.

#### A server that answers and closes at once

In the two cases with an early 408 the server keeps the connection open until the
client closes it. A server that closes at once, without reading the request, is not a
test, because the result differs from run to run. In 400 requests over TLS to such a
server 47 ended with an error instead of the 408: `Io` with -54 (`ECONNRESET`) from the
read of the response head, after the request had been written.

The answer is lost on the server's side. It is a second small piece after the session
tickets of TLS 1.3, so the server's system holds it back until the client acknowledges
the first piece (Nagle's algorithm), and the reset drops it. With `TCP_NODELAY` on the
server's socket no answer was lost in 400 requests. Without TLS no answer in one piece
was lost in 2,100 connections, and 96 of 300 answers in two pieces were lost when the
request was unread at the close. The packets were not captured.

The "handles:" cases say 512, the limit in the driver's manifest. The
self-hosted runtime has 127 handles, so a leak shows sooner there.

### Takeover 2026-12-19 (second agent on this lane)

Brief: finish `send_with` (one deadline per exchange, body limit, no
redirects unless a service sets one), keep-alive pool, mutual TLS; loopback
tests against Python `http.server`/`ssl`, `openssl s_server`, Node; named
constructors for each Rust client's settings; explicit trust list always;
expect CN-only and partial-wildcard refusals (REVIEW/protocols F1, F2).

State found (frozen compiler `target/head-d5d61bd/kamotsu`,
`XDG_CACHE_HOME=$PWD/target/xdg-cache`):
- `check`: passed, 6061 obligations, 582 functions, 407 examples.
- `test --native` (no world file): 417 of 421; the 4 failures are tokio's
  `deadline` clock examples, inconclusive without `--world`.
- `conformance/client` build: refused, 5 open overflow obligations in
  `main.mkt` (`fnv`, `encode`, `run_conc`). So `matrix.py` had never run
  against this code. The inherited scripts are loopback only (127.0.0.1,
  child `openssl s_server`/`node` on loopback, temp files under the cert
  directory's parent, removed); nothing touches git or installs anything.
- `header_value` takes the first field of a name; the table row for client 9
  claimed it refuses duplicates. Fixed by adding `single_header_value`.

Work done (2026-12-19):
- Explicit trust only (`TRUST_HOST`/`TRUST_PEM` removed, `E_ROOTS`),
  `mtls_config`, `plain_client`, `connect` re-checks `usable` before every
  handshake.
- webpki server-name rules after the handshake: first as reqwest's own
  `rq_names`; since the coordinator's second request (same day) by tokio's
  `tls_names` (`leaf_dns_verdict`, `host_kind`), with `rq_names` deleted
  after a case-by-case comparison (see "Comparison of `rq_names` with
  tokio's `tls_names`"). New refusal before connecting: an https host that
  is not a name under webpki (`E_BAD_NAME`).
- `rq_profiles`: one constructor per Rust client, values read from the Rust
  sources listed in the mapping table; `default_config()` follows no
  redirect.
- `single_header_value`; the inherited `basic_auth` example corrected (it
  stated `E_VALUE` where the function returns 0).
- Conformance driver builds (overflow fixes in `fnv`, `encode`, `run_conc`);
  new matrix cases: truncated and malformed responses, empty trust list,
  plain client and https, CN-only and wildcard certificates, profiles,
  connect timeouts, idle expiry, handle exhaustion (driver `max_handles`
  512), DER name corpus; `conformance/run.sh` makes a fresh PKI per run and
  deletes it. After the switch to tokio: trailing-dot host, trailing-dot
  certificate, two hosts the url parser accepts but webpki does not, 16 more
  DER edge cases, and 60,000 more random name pairs.

Commands (frozen compiler, private cache), each run on 2026-12-19:

```sh
cd /Users/takemiyamakoto/soramitsudev/makoto/libraries/reqwest
K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu
XDG_CACHE_HOME=$PWD/target/xdg-cache $K --package . check
XDG_CACHE_HOME=$PWD/target/xdg-cache $K --package . test --native --world conformance/world.json
sh conformance/run.sh
```

Results after the switch to tokio's `tls_client_handle` (2026-12-19,
check and tests ended 11:44:48, matrix ended 11:45:57; tokio as copied in at
11:29:06 and verified by the coordinator at 11:34):
- `check`: passed, 6989 obligations accepted, 628 functions, 29 spec
  functions, 14 lemmas, 457 examples (6 s).
- `test --native --world conformance/world.json`: interpreter 471 of 471;
  native 351 agree, 0 disagree, 120 not run natively (K0506). `grep -B1
  differs` on the log finds nothing (no example whose observed outcome
  differs from the stated one), and every `admits` line says "observed the
  same outcome".
- `sh conformance/run.sh`: driver build accepted 7128 obligations and
  linked; 123 of 123 matrix cases passed: the 114 earlier cases (every
  refusal case among them; the CN-only cases now expect -85) plus 9 new:
  the trailing-dot host one layer down (OpenSSL -100), 4 "ownership:"
  cases (`rqc rawtls`: Ok returns the same handle, then close 0 and close
  again -9; after a refused upgrade by tokio's name check, by OpenSSL, and
  before the handshake for empty roots, close answers -9), and 4 "pool:
  handshake failure ..." cases (good, failure, good, failure, good on one
  client: one connection opened, reused twice, nothing stale, for a name
  refusal, an expired leaf, an untrusted CA, and a host refused before
  connecting). Log `target/matrix-final5.log`.

Which layer answers a trailing-dot host: in reqwest the `url` parser
refuses `https://localhost./` (-98) before any connection, so neither TLS
layer sees it. One layer down (`rqc rawtls localhost.`), tokio's
`tls_client_handle` returns `HOST` -100: OpenSSL's hostname check in the
frozen host (3.5.10, `X509_check_host` keeps the dot) fails the handshake;
tokio's own `host_kind`/`leaf_dns_verdict` would accept it, as webpki does.

Results of the second pass (name check from tokio, own handshake;
2026-12-19, 11:00-11:03; tokio as verified by the coordinator at 10:47):
- `check`: passed, 6940 obligations accepted, 627 functions, 29 spec
  functions, 14 lemmas, 454 examples (6 s). (Before the switch, with the
  same tokio: the coordinator measured 7172; the difference is `rq_names`
  and its examples.)
- `test --native --world conformance/world.json`: interpreter 468 of 468;
  native 348 agree, 0 disagree, 120 not run natively (K0506: "cannot
  manufacture a linear resource", "a linear result needs an explicit
  consumer", values holding `Shared<..>`; most are tokio's examples) (15 s).
- `sh conformance/run.sh`: driver build accepted 7075 obligations and
  linked; 114 of 114 matrix cases passed: the 109 earlier cases, every
  refusal case among them, plus 5 new ones (about 3 minutes; log in
  `target/matrix-final4.log`).

Earlier results, before the switch (same commands): `check` 6893
obligations; native 465/465, 345 agree; matrix 109 of 109. It needs `/opt/homebrew/bin/python3.12`,
  `openssl` (4.1 here) and `node` (v26.14.0 here; without it the Node cases
  are not run and the script prints so). Run it detached when the shell kills commands after 10
  minutes. Back-to-back runs can exhaust macOS's ephemeral ports (each run
  leaves several thousand loopback connections in TIME_WAIT); one run
  failed `openssl s_server -tls1_3` with `EADDRNOTAVAIL` (-49) that way
  before the handle cases were reduced from 4,200 to 1,500 connections.

What the matrix covers (case names as printed by `run.sh`):
- status, fields, bodies: "plain http GET", "request shape", "POST json
  body", "POST form body", "PUT 3 MiB", the "framing:" cases;
- timeouts: "timeout:" (head, body, chunk, stalled upload, connect never
  answered, connect_timeout 500 ms, TLS handshake), "profile fi_time_anchor";
- oversize: "framing: ... one over the limit -> limit", "response head over
  417792 bytes", "Node chunked response over the limit";
- truncated and malformed: "truncated response (empty|head|body|chunk|
  lastchunk)", "malformed response (status|version|garbage|fieldname|fold|cl|
  dupcl|lf|nul|chunksize|chunkcrlf|te)";
- certificates: "tls: certificate for another name", "untrusted CA",
  "expired certificate", "empty trust list", "CN-only", "partial wildcard",
  "wildcard", the "names:" corpus;
- client certificates: "mtls: client certificate accepted", "missing client
  certificate", "client certificate from another CA", "openssl s_server
  -Verify 1", "profile gateway_mtls";
- reuse: "pool:" (reuse, close, stale, never retried after sending, idle
  timeout, 64 callers, handshake failures between reuses), "handles:",
  "interop: ... keep-alive";
- handle ownership after an upgrade: "ownership:";
- peers: Python `http.server` over `ssl` (HTTP/1.1 and 1.0), `openssl
  s_server -tls1_3 -www` and `-tls1_2`, Node `https`.

Dependencies at the time of the runs: `tokio` checked (the review-fix
lane's `tls_names` was mid-edit at 10:07 and made the build fail once; it
checked from about 10:11). reqwest imports `tls_names::host_kind` and
`socket::tls_client_handle`.

Scratch left in `target/`: `check1-5.log`, `check4.keep.log`, `probe1`,
`probe2` and `pki` (the previous agent's; `pki` holds its throwaway test
keys from 2026-12-18; its removal is the owner's decision), `xdg-cache` (the
compiler cache), `final-check2.log`, `final-check3.log`,
`matrix-final4.log`, `matrix-final5.log`, `make_certs.log`, and `cmp1.log`
(the `rq_names`/`tls_names` comparison output). Also from the third pass,
because the harness refused the removal command: `pki-run2` (throwaway test
keys made at about 11:43 for a targeted run; to be deleted),
`make_certs_run2.log`, `probe-tls2.log`, `check11.log` to `check16.log`
(intermediate checks) and `build8.log`.
