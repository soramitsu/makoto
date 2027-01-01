# actix_web — the HTTP/1.1 server library for the Makoto port (notes)

Lane owner: the `actix_web` lane (brief restated below). Taken over on
2026-12-19 from an agent cut off at about 23:15 on 2026-12-18; that agent
left no notes. Keep this file current after every milestone.

## Brief (restated)

Replace actix-web for the four Niue services (niue-core, operator-gateway,
niue-fi-core backend, kyc-vault), built on the ready libraries `http1` and
`tokio`: connection loop; route table with actix-web's 404/405 rules; the JSON
gate and the 413 rules; CORS through `h1_cors`; keep-alive, pipelining and
timeouts; chunked streaming; graceful stop; the 101 hand-off for WebSocket.
Then a demo server carrying the operator gateway's and Core's route tables,
driven from Python and curl on loopback, and a 200,000-request soak that
records RSS at intervals and shows it flat. Match actix-web 4.15.0,
actix-http 3.18.12 (gateway: 3.13.6), actix-cors 0.7.2, actix-router 0.5.4
(the services' Cargo.lock files). Write only inside `libraries/actix_web`.

## Status

| date | state |
|---|---|
| 2026-12-18 23:11 (previous agent) | `check` passed, 5073 obligations; `test --native` 299 agree, 0 disagree, 166 not run natively |
| 2026-12-19 09:46 (re-run, frozen compiler) | `check` passed, 5073 obligations, nothing open (555 functions, 448 examples) — no source changed |
| 2026-12-19 10:13 | `aw_response::payload_error(E_INCOMPLETE)` fixed (it gave the `web::Json` text; `web::Bytes` answers with the bare `PayloadError` text). Demo server `conformance/demo` written: `check` passed (5590 obligations), `build` linked; curl smoke test served 4 requests and stopped gracefully |
| 2026-12-19 10:20 | `conformance/drive.py` (now `drive.sh`): 82 of 82 cases pass (raw sockets, curl, 64 concurrent connections, graceful stop, the three 5-second timeouts) |
| 2026-12-19 10:25 | `conformance/soak.py` (now `soak.sh`): 200,000 requests, 0 errors, RSS 4.1–4.5 MiB while serving, PASS (details under "Conformance"); 1,000,000-request runs show no leak but slow malloc-zone growth (see "Soak and memory") |
| 2026-12-19 10:29 | `http1` (h1_cors, h1_chunked) and `tokio` (socket, new `tls_names`) were mid-edit by the review-fix lane (a rebuild at 10:28 failed inside `h1_cors`); the runs above used the 10:13 binary |
| 2026-12-19 10:35–10:56 | Added: `content_type_form` + `form_error` + `E_FORM_CONTENT_TYPE` (`web::Form`, used by the backend's Apple callback); `State::buffered`, `State::take_buffered_into`, `Upgraded::into_stream` (the `websocket` lane's request); `open_tls` now uses `tls_server_no_client_auth`, new `open_mtls` (tokio review fix); `E_MALFORMED` answers with actix's `EncodingCorrupted` texts per extractor (was an empty 400). Dependencies at their final review-fix versions (last edit 10:30:29) |
| 2026-12-19 10:56 | `check` passed: 5954 obligations, nothing open (592 functions, 479 examples) |
| 2026-12-19 10:59 | `test --native --world conformance/world.json`: 496 of 496 in the interpreter; natively 319 agree, 0 disagree, 177 not run natively |
| 2026-12-19 11:00 | demo `build`: 6030 obligations, linked (sha256 261247616a92…); `drive.py` 90 passed, 0 failed; `soak.py 200000 16` PASS (0 errors, RSS 4288–4528 KiB, growth 128 KiB) |

## Commands of the runs above

From `/Users/takemiyamakoto/soramitsudev/makoto/libraries/actix_web`, with
`K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu`
and `export XDG_CACHE_HOME=$PWD/target/xdg-cache`:

- check: `$K --package . check`
- native tests: `$K --package . test --native --world conformance/world.json`
  (the world file, a copy of `tokio/conformance/world.json`, supplies clock
  readings for tokio's `deadline` examples; without it those four are
  inconclusive and the run exits 3)
- demo build: `$K --package conformance/demo build` (binary
  `conformance/demo/target/debug/actix_web_demo`)

The peer of the conformance run builds with the self-hosted tools. Build the demo
server with the `kamotsu` that `toolchain/driver/build.sh` makes, which accepted all
6,182 obligations on 1 January 2027. `makoto-package` alone refuses
`stream(conn: &Conn, st: &mut State, req: Request, cfg: &Settings)`, which takes a
linear value after other parameters. DEMO below is the binary from the demo
build above. From the repository root, with `BIN=target/toolchain`:

```sh
sh libraries/tokio/conformance/build.sh plain libraries/actix_web/conformance/peer target/actix-web-peer
sh libraries/actix_web/conformance/drive.sh DEMO target/actix-web-peer [fast]
sh libraries/actix_web/conformance/soak.sh DEMO target/actix-web-peer [TOTAL [REQUESTS]]
sh libraries/actix_web/conformance/memory.sh DEMO target/actix-web-peer [TOTAL...]
```

`drive.sh` has 92 checks. `fast` skips the three timeouts of 5 seconds.
`drive.py` stays because `scripts/check-services-frameworks.py` runs it and
reads its last line, `passed 90, failed 0`.

## Public API

Modules are prefixed `aw_` (module names are global in a linked program).

### `aw_config` — per-service settings

`Settings` (all fields public) and `defaults()`: actix's defaults
(head 131,072 bytes, 96 fields, keep-alive 5 s, head timeout 5 s, linger
1 s) plus limits actix does not have (body timeout 30 s, write timeout 30 s,
chunk line 4096, trailer 8192, max body 16 MiB, 1,000,000 requests per
connection). CORS fields mirror the actix-cors builder calls the services
make; `default_headers` is `DefaultHeaders` (`name: value\r\n` lines). Share
one `Settings` per server as `Shared<Settings>` and pass `&*cfg`.
Call `check(&settings)` before the server starts: it refuses lists of origins or methods
over `h1_cors::MAX_LIST` bytes (they would allow nothing) and more than 96 fields.

### `aw_route` — the route table as data

One constant byte string, one route per line, `METHOD PATTERN ID`:

```
GET /healthz 1
POST /v1/auth/session 3
@POST /v1/redemptions/{operation_id}/maker 8
```

- A plain line is `App::route` / `Scope::route(path, web::method())`: the
  method guard sits on the resource, so a wrong method falls through to later
  lines and, if nothing matches, to actix's default 404.
- A `@` line is `web::resource(path).route(web::method())`: once the path
  matches, this line and the consecutive `@` lines with the identical pattern
  decide: the first with the request's method, else 405 with `Allow`.
- `{name}` captures one non-empty run up to the next `/` (actix-router's
  `[^/]+`); everything else matches byte for byte, trailing slash included.
- Paths are matched after actix-router's requoting (`requote`: `%XX` decoded
  except `%`, `/`, `+`; malformed escapes kept).

`route(table, method, path, caps, count)` returns the route id (1..=65535),
`NOT_FOUND` (0), `METHOD_NOT_ALLOWED` (-1) or `TABLE_ERROR` (-15).
`allowed(table, path, out)` writes the `Allow` value. `check_table(table)`
validates a table once at start-up.

The service writes its dispatch as a `match` on the id (no closures or
generic handlers are needed).

### `aw_request` — `RequestData`

What a handler reads: method (`method_is`, `is_head`), the requoted path
(`path`, `path_is`), captures (`capture(k, span)`), query parameters
(`query(name, span)`, raw spans into `head`), headers (`header`,
`single_header`, both case-insensitive, spans into `head`), the gateway's
bearer rule (`bearer`), actix's JSON content-type rule
(`content_type_json`), the `web::Form` content-type rule
(`content_type_form`), and the body once read (`body`). `route(table)`
routes and stores id and captures; `allowed(table, out)` gives the 405 list.

### `aw_response` — responses as values

`Response { status, headers, names, body, close, failed }` with `new`,
`empty`, `json`, `text`, `header(name, value)` (lower-cases the name, refuses
non-token names and CR/LF/NUL in values and sets `failed`), `append`,
`has_header`, plus actix's own error responses: `not_found()` (404, empty),
`method_not_allowed(allow)` (405 + `allow`), `json_error(code, length,
limit)` (the `web::Json` extractor's errors), `payload_error(code)` (the
`web::Bytes` extractor's), `form_error(code, length, limit)` (the `web::Form`
extractor's: `E_FORM_CONTENT_TYPE` 415, overflow 413, cut short 400),
`json_deserialize_error(message)`. A response with
`failed` set is answered with an empty 500 and the connection closes.

### `aw_server` — accept side

`new(bound)` → `Server` (cheap handle; `clone` into each task), `admit(deadline)`
→ a linear `semaphore::Permit` (the live-connection bound, actix's
`max_connections`), `stop()`, `stopped()`, `shutdown(deadline)` (stop, then
wait until every permit is back: graceful stop), counters (`accepted`,
`served`, `lost`, `live`). `bind(host, port, backlog)` → linear `Listener`
with `port()`, `accept(deadline)`, `close()`.

### `aw_conn` — one connection, served by one task

- `state(&srv)` → `State` (buffers, clock, flags; owned by the task).
- `open(Some(stream))` → linear `Conn`; `open_tls(Some(stream), chain, key,
  alpn, timeout)` (TLS 1.3, no client certificate:
  `tls_server_no_client_auth`); `open_mtls(Some(stream), client_roots, chain,
  key, alpn, timeout)` (client certificate required; empty `client_roots`
  gives `None`, proved). Changed 2026-12-19 after tokio's review fix made
  `tls_server` refuse empty roots; `open_tls` lost its `client_roots`
  argument (no caller outside this package).
- `conn.next(&mut st, cfg)` → `Option<Request>` (linear). Reads the next head
  with the deadlines below, answers dispatcher-level errors itself (400, 408,
  413, 431, then close), answers CORS preflights itself, sends `100 Continue`
  when asked, and returns `None` when the connection is done.
- `conn.read_body(&mut st, &mut req, limit, cfg)` and `read_json(..)` (the
  `web::Json` gate: content type first, then the declared length against the
  limit, then the body) → `READ_OK` or an `E_*` code that `json_error` /
  `payload_error` turn into actix's response.
- `conn.respond(&mut st, req, resp, cfg)` consumes the request and writes the
  response with `content-length`, `connection` when needed, `date`, CORS
  fields and default headers. HEAD answers carry no body bytes.
- `conn.start_stream(..)` → linear `Chunked`; `send_chunk`, `end_stream`
  (chunked on HTTP/1.1, close-delimited on HTTP/1.0).
- `conn.upgrade(..)` → `Option<Upgraded>` (see next section).
- `conn.close(&st, cfg)`: half-close, drain unread bytes for up to `linger_ms`
  when some may be in flight, release the socket.

Linearity gives the per-request guarantees: a `Request` is consumed only by
`respond`, `start_stream` or `upgrade`, so every request is answered exactly
once; a `Conn` must be closed or upgraded on every path; a `Chunked` must be
ended.

## The 101 hand-off (for the `websocket` lane)

This API exists and checks today (signatures in `src/aw_conn.spec.mkt`):

```
// in the connection task, after `let req = conn.next(&mut st, cfg)` returned
// a request whose route is the WebSocket route:
//   1. validate the handshake from `req.data` (method_is(b"GET"),
//      header(b"upgrade", ..), header(b"sec-websocket-key", ..),
//      header(b"sec-websocket-version", ..); spans index `req.data.head`).
//   2. on failure answer normally: conn.respond(&mut st, req, resp_400, cfg)
//   3. on success build the 101:
let mut resp: aw_response::Response = aw_response::new(101);
let a: bool = resp.header(b"upgrade", b"websocket");
let b: bool = resp.header(b"sec-websocket-accept", &accept_value);
// `connection: upgrade` is added by the library unless `resp` already has a
// Connection field (actix's ResponseBuilder::upgrade does the same).
let up: Option<aw_conn::Upgraded> = conn.upgrade(&mut st, req, resp, cfg);
//   `upgrade` consumes the Conn. It writes the 101 head (status line,
//   resp's headers, default headers, CORS actual-response fields, date,
//   no content-length, final CRLF) and hands over the transport.
//   None: the 101 could not be written; the transport is already closed.
let first: Vec<u8> = st.take_buffered();   // bytes after the request head
//   (a client may send its first frame in the same packet as the head).
match up {
    Some(u) => {
        // u.read(&mut buf, deadline_ms) -> count, 0 at end of stream,
        //   aw_conn::UP_TIMEOUT (-1), UP_ERROR (-2), UP_CLOSED (-9)
        // u.write_all(&bytes, deadline_ms) -> bool
        // u.shutdown_write() -> bool (TCP half-close / TLS close_notify)
        // u.is_tls()
        let closed: i64 = u.close();     // Upgraded is linear: must be closed
    }
    None => {}
}
// the task then releases its server permit as for any connection.
```

**Hand-over to `ws_io` (preferred; asked by the `websocket` lane,
2026-12-19).** Instead of reading and writing through `Upgraded`, take the
stream itself, so `ws_io::Io` and its proved properties apply unchanged:

```
let up: Option<aw_conn::Upgraded> = conn.upgrade(&mut st, req, resp, cfg);
match up {
    Some(u) => {
        // 1. the bytes received after the upgrade request head (a first
        //    frame, or anything pipelined): move them, no allocation.
        let held: usize = st.buffered();
        let n: usize = st.take_buffered_into(&mut inb);   // inb: ws_conn's inbound window
        //    n == held, or 0 with nothing moved when inb is shorter than held
        //    (st keeps them; refuse the connection then).
        //    contract: out[j] == old(buf)[old(start) + j] for j < n.
        // 2. the stream: Ok(Ok(tcp)) / Ok(Err(tls)) / Err(UP_CLOSED); reads
        //    and writes nothing.
        let io: Result<Result<socket::TcpStream, socket::TlsStream>, i64> = u.into_stream();
        // match io { Ok(Ok(t)) => Io::Tcp(t), Ok(Err(t)) => Io::Tls(t), Err(_) => Io::Gone }
        // ws_conn::open(true, .., .., n) with pending = n bytes at inb[0..n)
    }
    None => {}
}
```

What has been read at hand-over (`into_stream` contract): the 101 head is
written in full; the connection read from the stream only into its `State`,
so every byte after the upgrade request head (less what `read_body` consumed,
if the service called it) is in the `State`, and nothing past those bytes has
been read. Over TLS, records decrypted ahead stay inside the `TlsStream` and
come out of its next read. `take_buffered` (the `Vec` form) loses the bytes
if its allocation fails; use `take_buffered_into` where that matters. The
demo's `GET /__demo/ws-stream` (route 906) uses this path and the driver
checks a pipelined request plus a first frame plus 3,000 random bytes sent
with the head arrive first and in order, then a 100,000-byte echo.

Rules: the host allows one blocking operation per socket at a time (tokio
NOTES), so read and write from the same task (interleave with short read
deadlines). Deadlines are absolute `os_steady_ms` values (`deadline::after`).
The library does not parse frames; the `websocket` library owns the frame
codec and the close handshake.

## Behaviour and its actix source

| behaviour | here | actix source |
|---|---|---|
| head limit 131,072 bytes, 96 fields → 431, close | `read_head`, `H_LARGE` | actix-http `h1/decoder.rs` `MAX_HEADERS`, dispatcher `MAX_BUFFER_SIZE`, `ParseError::TooLarge` → 431 |
| malformed head → empty 400, close | `H_BAD` | dispatcher "malformed requests should be responded with 400" |
| first request: 408 after 5 s from connection start, even with no byte | `read_head` head deadline from `opened` | dispatcher `head_timer` armed at first poll (`STARTED`), `poll_head_timer` sends 408 |
| idle between requests: close without response after 5 s | `H_IDLE` | `poll_ka_timer`: SHUTDOWN, no response |
| later requests: head deadline 5 s from their first byte | stricter than actix | actix arms the head timer once per connection, so a slow later head has no deadline there |
| `Expect: 100-continue` (HTTP/1.1) → `HTTP/1.1 100 Continue` before the body | `next_step` | dispatcher `send_continue` |
| pipelining: requests already buffered are served in order | `next` reads from the buffer first | dispatcher queue of up to 16 messages |
| `Connection: close` / HTTP/1.0 keep-alive | `h1_framing::keep_alive`, `head_start` | encoder `ConnectionType` |
| Content-Length above `max_body` → 413, close | `check_request` | (actix has no global limit; extractors do it) |
| unknown path → empty 404 | `aw_route::NOT_FOUND`, `not_found()` | `app_service.rs` default service |
| `@` resource, wrong method → empty 405 with `Allow` listing every method guard checked so far | `METHOD_NOT_ALLOWED`, `allowed` | `resource.rs` default service, `guard::RegisteredMethods` accumulated per request |
| plain route, wrong method → 404 | falls through | `Resource::new(path).add_guards(route.take_guards())` |
| HEAD is not GET | routed as the method `HEAD` | actix routes by exact method |
| JSON gate: content type (subtype `json` or `+json`) first → 400 "Content type error"; then Content-Length > limit → 413 "JSON payload (N bytes) is larger than allowed (limit: L bytes)."; streamed overflow → 413 "JSON payload has exceeded limit (L bytes)."; EOF → 400 "Error that occur during reading payload: payload reached EOF before completing: None" | `read_json`, `json_error` | actix-web 4.15 `types/json.rs` `JsonBody::new`/`limit`/`poll`, `error/mod.rs` |
| `web::Bytes` over the `PayloadConfig` limit → 413 "payload reached size limit"; cut short → 400 "payload reached EOF before completing: None" | `payload_error` | actix-http `PayloadError::Overflow`, `Incomplete(None)` |
| `web::Form`: content type `application/x-www-form-urlencoded` with a known charset first → 415 "Content type error."; Content-Length > limit (default 16384) → 413 "URL encoded payload is larger (N bytes) than allowed (limit: L bytes)."; EOF → 400 "Error that occur during reading payload: payload reached EOF before completing: None." | `content_type_form`, `form_error` | actix-web 4.15 `types/form.rs` `UrlEncoded::new`/`poll`, `error/mod.rs` `UrlencodedError` |
| HTTP/1.1 without `Host`, or two `Host` fields → 400; `Transfer-Encoding` on HTTP/1.0 → 400 | `check_request` | actix-http 3.18.12 `h1/decoder.rs` (the gateway's 3.13.6 accepted a missing Host) |
| CORS preflight answered by the middleware (200 or 400 with actix-cors's text, no content type) | `next_step`, `preflight_error` | actix-cors 0.7.2 `handle_preflight` |
| CORS actual request: never refused; allowed Origin echoed; Expose-Headers, credentials, `Vary` on every response | `head_cors` → `h1_cors::write_cors_actual` | actix-cors `augment_response_headers`, `add_vary_header` |
| DefaultHeaders added outside CORS, only when the response lacks the name (preflights included) | `put_defaults` | actix-web `middleware/default_headers.rs`; kyc-vault wraps Cors in DefaultHeaders |
| `Date` on every response | `aw_date::http_date` | actix-http `date.rs` |
| 101: status line, headers, `connection: upgrade`, no length | `upgrade` | `ResponseBuilder::upgrade`, `ws::handshake_response` |
| streaming: chunked on 1.1, close-delimited on 1.0 | `start_stream` | encoder `BodySize::Stream` |
| streamed 1xx, 204 and 304: the head alone, no `transfer-encoding`, chunks dropped | `start_stream`, `no_body` | RFC 9112 6.1 and 6.3 (not compared with the pinned encoder) |

Note on 415: actix-web 4.15 answers a JSON content-type error with **400**,
not 415 (`JsonPayloadError::status_code`: only `OverflowKnownLength` and
`Overflow` are 413, `Payload` follows the inner error, everything else 400).
`http1/NOTES.md` ("JsonConfig ... 415 on content type") is wrong on this
point. 415 comes only from `web::Form` (`UrlencodedError::ContentType`),
used by one backend route (the Apple sign-in callback, `auth.rs`
`web::Form<AppleOAuthCallbackQuery>`, default `FormConfig`); the library
gives it as `content_type_form` + `form_error` (2026-12-19 10:35).

## Differences from actix (deliberate or forced)

- Header order on the wire: actix writes its `HeaderMap` in hash order; here
  the service's order, then default headers, CORS fields, `date`, framing.
  Differential runs must compare header sets, not bytes.
- `Vary`: actix appends its CORS list to an existing `Vary` value; here a
  separate `vary` line is written (RFC 9110 §5.3: the same list).
- `expose_any_header`: actix lists the response's header names from a
  `HashSet` (random order) and includes `access-control-allow-origin` when it
  set it; here the names the service set, in first-set order.
- Request bodies with `Content-Encoding` are not decompressed (actix's
  `compress-*` features decompress gzip/br/zstd request bodies in the Json and
  Bytes extractors). Such a body reaches the service as is, and the JSON parse
  fails with 400. Owner decision: refuse with 415, or add gzip via `flate2`.
- Limits actix does not have: body deadline (408 and close), write deadline
  (connection dropped), chunk-line and trailer limits, requests per
  connection, head deadline for later requests.
- A response written while its request body is unread and not fully
  buffered closes the connection (after lingering); actix keeps reading and
  discarding the body. Same status and body, but no keep-alive.
- TLS is TLS 1.3 only (host runtime). The services do not terminate TLS in
  actix (nginx does), so `open_tls` is unused by them.
- Malformed chunked body (bad size, bad delimiter, or over `h1_chunked`'s
  chunk-line overhead bound): the extractor's 400 text for
  `PayloadError::EncodingCorrupted` (`json_error` / `payload_error` /
  `form_error` with `E_MALFORMED`), then close. actix-http's dispatcher also
  queues an empty 400 behind the handler's answer before closing, so actix
  sends two responses to that one request; the second is not reproduced.
  actix has no chunk-line overhead bound: a body whose size lines carry more
  than 1024 bytes of extensions beyond 16 + 2 x chunk-size per chunk is
  accepted there and refused here (review F3, `http1` lane).
- `web::Form` charsets: actix accepts any WHATWG encoding label in the
  `charset` parameter and decodes the body with it; here only the UTF-8
  labels are accepted, others get 415. The one form route is Apple's
  callback, which sends no charset.
- `web::Form` streamed overflow: actix prints the bytes held when the limit
  was crossed (`body.len() + chunk.len()`, which depends on how the chunks
  arrived); `form_error` prints the `length` its caller passes
  (`req.data.declared`, 0 for chunked bodies). Status and the rest of the
  text match.
- Missing `Host`: 3.18.12 (Core, backend, vault) answers 400; the gateway's
  3.13.6 served it. Here every service answers 400 (owner decision listed).
- Absolute-form request targets (`GET http://h/p HTTP/1.1`) get 400 here;
  actix routes them by path. No client of the services sends them (nginx
  forwards origin form).
- `served` in the server counters excludes CORS preflights, which `next`
  answers itself.
- Scopes are flattened into one table. actix tries a scope's routes only and
  never later siblings once the scope prefix matches; no service registers a
  sibling that a scope would shadow (checked by the survey of the four
  `main.rs` files), so a flat table gives the same answers. Keep it so when
  porting a table: order lines as actix registers them.

## Checker limits met (minimal forms)

(The previous agent did not record any; these were met on 2026-12-19.)

1. **A closure inside a `match` arm is refused** (E0207 "closures and function
   types"), although the same `task::spawn(move || f(s, p))` at the top level
   of a function body is accepted:
   ```
   match srv.clone() { Some(h) => { let t = task::spawn(move || serve(h, s, p)); ... } None => ... }
   ```
   The demo spawns at the top level and passes the `Option<Server>` into the
   task, which matches it there.
2. **`spec` is a keyword** (E0100 on `fn spec(..)`).
3. **An index assignment into a `Vec<u8>` loses the length** in a loop
   invariant (`for k in 0..n invariant v.len() == n { v[k] = x; }` leaves
   `invariant_preserved` open); the same loop over a `&mut [u8]` parameter
   proves. Fill through a slice helper.
4. **A three-level `match` on an `Option<Result<..>>` result in `ensures`**
   gave "unsupported logic function application" (K0207); two levels prove.
   And **a stream cannot be written as an example literal** outside tokio
   (its `handle` field is private, E0333), so a function returning
   `Option<stream>` from the only constructible input (`io: None`) has no
   possible negative example; `into_stream` returns `Result<.., i64>` so
   `Err(-9)` / `!= Err(-2)` can be written.
5. **`old(self.buf)[i]` in an `ensures`** needs the index bound inside the
   same implication (`result > 0 ==> start + result <= old(buf).len() &&
   forall ..`); stated only in another clause, `spec_wf` stays open.

## Inherited files (review on take-over, 2026-12-19)

- `src/*.mkt`: 4089 lines; read in full. Nothing outside the lane's purpose:
  no host other than the peer, no file or process access.
- `target/gen/*.py` (cfg.py, conn_ex.py, lit.py, refs.py, req.py): generator
  scripts that rewrite this package's own `src/aw_config*`, `src/aw_conn.spec.mkt`
  and example literals. Local file writes only, inside the package.
- `target/probe3/`: a throwaway probe package (linear value in an enum
  through `mem_replace`), depends on `../../../tokio`.
- `target/check-warm.log` refers to a deleted `aw_probe` module; stale.
- Bug found and fixed: `payload_error(E_INCOMPLETE)` returned the
  `web::Json` text ("Error that occur during reading payload: ..."); the
  `web::Bytes` extractor answers with the bare `PayloadError` text.
- `State::take_buffered` silently loses the bytes if its allocation fails
  (`push_all`'s result ignored in `leftover`); kept for compatibility,
  documented, and `take_buffered_into` added for callers that must not lose
  them.
- `E_MALFORMED` was answered with an empty 400; actix's extractors answer
  with the `EncodingCorrupted` text (fixed).
- The inherited `target/test.log` (2026-12-18 23:18, "465 of 465", "299
  agree") passed tokio's `deadline` examples, so that run must have had a
  world file, but its command was not recorded; without one those four
  examples are inconclusive and the run exits 3 (seen 2026-12-19 10:38).
  `target/check.log`, `target/test.log`, `target/check-warm.log` and
  `target/kamotsu/` are the previous agent's and are left in place.

## Owner decisions

- Request `Content-Encoding` (above).
- The body/write deadlines and the head deadline on later requests are
  stricter than actix (values in `aw_config::defaults`).
- `Host` required on HTTP/1.1 for the gateway too (its actix-http 3.13.6
  did not require it).
- Absolute-form targets refused with 400.
- `web::Form` with a non-UTF-8 charset refused with 415.
- Allocator: RSS grows slowly from malloc-zone fragmentation under 8 worker
  threads (no leak; "Soak and memory"). If it matters at months of uptime,
  the compiler's mimalloc option (`MK_MIMALLOC` in the runtime) is the lever;
  not this library's.

## Requests to other lanes

- `http1`: correct "415 on content type" in NOTES.md (actix-web 4.15 gives 400).
- `websocket`: `Upgraded::into_stream` and `State::take_buffered_into` exist
  as asked (see "The 101 hand-off"); no adapter loop is needed.
- `serde_json` / services: the JSON gate (`read_json`) checks content type,
  then Content-Length against the limit, then reads the whole body; it parses
  nothing. The parse error and its text come from the decoder the service
  calls on `req.data.body` and go out through `json_deserialize_error(message)`
  (actix: 400 "Json deserialize error: <serde message>"). So serde's text and
  order (AGENTS.md "Found on 2026-12-19") are the decoder's job; this
  library only guarantees that a body reaches the decoder whole, after the
  content-type and length checks, as actix's `JsonBody` does.

## Conformance

### Demo server (`conformance/demo`)

`actix_web_demo <mode> <port> [<bound>]`, loopback only, prints `port N`.
Modes: `g` operator gateway (8 routes, CORS one origin / 4 methods / 5
headers / max-age 600, JSON limit 8192 with the gateway's 400
`INVALID_REQUEST` mapping, PayloadConfig 8192); `c` niue-core (31 routes, the
four `web::resource` routes with JSON limits 16384/1024/1024/1024, CORS from
the deploy example with any header, expose any, max-age 3600); `v` kyc-vault
(18 routes, every /v1 route a `web::resource`, DefaultHeaders, 25 MiB bodies,
the decrypt stream, the WebSocket route as a 101 hand-off). Handlers are
canned: they read through the library's gates and echo. Every table ends with
`/__demo/{stats,stream,ws,stop,slow}`. After `POST /__demo/stop` the server
stops accepting, waits for every connection (30 s) and prints its counters.
The demo is also the template a service follows: `main` (accept loop, admit,
spawn), `serve` (one connection task), `run` (request loop), `dispatch`
(`match` on the route id), `upgrade_echo` (the 101 hand-off).

### Driver (`conformance/drive.sh`)

`conformance/peer` is a program of its own that uses only the standard
library: raw connections, valid and broken requests, and the checks of the
answers. The script adds the curl cases. Expectations are written from the actix sources (each case names its
source), not from the Makoto code. Last full run 2026-12-19 11:00:
**90 passed, 0 failed** (log `target/drive-full.log`). What is covered:

- routing: App::route wrong method → 404, unknown path, trailing slash,
  HEAD ≠ GET, case-sensitive method, requoting (`%68ealthz`, `%2F` kept,
  `%6F` decoded, malformed escape kept), empty capture → 404,
  `web::resource` wrong method → 405 with `Allow` (one and two methods),
  literal resource before a capture resource;
- JSON gate: content types (`application/json`, with charset,
  `+json`, `text/json` accepted; `text/plain`, `application/jsonx`, none
  refused), content type checked before the length, OverflowKnownLength and
  Overflow texts at the exact limits, cut-short body text, the gateway's
  400 envelope mapping, an 800 KB body under 2 MiB;
- `web::Bytes`: 413 over the PayloadConfig limit, at-limit accepted, chunked
  decode and streamed overflow, malformed chunked → 400 "can not decode
  content-encoding" and close, `h1_chunked`'s chunk-line overhead bound
  (200 one-byte chunks with 40-byte extensions refused; 2000 plain one-byte
  chunks and 10 extended ones accepted), incomplete body text;
- `web::Form` (route `POST /__demo/form`, default `FormConfig`): accepted
  content types and UTF-8 charset labels, 415 for none / JSON / multipart /
  unknown charset / latin1 (library choice), content type before length,
  413 Overflow text at 16385 and 16384 accepted, cut-short text, malformed
  chunked text; the JSON gate's malformed-chunked text;
- CORS: actual requests (allowed, refused origin passes without ACAO, 404
  carries ACAO and Vary), preflight accepted (methods/headers as sets,
  max-age), the four refusal texts with no content type and no Vary, OPTIONS
  without ACRM routed, any-header echo, expose-any lists the service's names,
  vault preflights carry DefaultHeaders;
- connection: keep-alive, 10 pipelined requests, HTTP/1.0 with and without
  keep-alive, `Connection: close`, `Expect: 100-continue`, 431 over 131,072
  bytes and over 96 fields (96 accepted), 400 for a malformed request line,
  a space in a field name, CL+TE, conflicting CL, absolute form (library
  choice), missing Host on 1.1, two Host fields, TE on 1.0; 413 above
  `max_body`; first-request 408 after 5 s with no byte and with a partial
  head; keep-alive idle close after 5 s with no response;
- streaming: chunked on 1.1 then keep-alive continues, close-delimited on 1.0;
- streamed 204 and 304 (`GET /__demo/stream?status=204`): the head alone, no
  `transfer-encoding`, then the next answer on the same connection, close on 1.0;
- bodies of 1024, 1025 and 65,536 bytes (`/__demo/page`), on both sides of the size
  from which the library joins the body to the head: HEAD gives the length alone, GET
  the body;
- 101: status line, `connection: upgrade`, no framing fields, the bytes sent
  with the head handed over, raw echo, close on peer EOF; the same through
  `into_stream` + `take_buffered_into` (route 906) with a pipelined request,
  a frame and 3,000 random bytes sent with the head, then 100,000 bytes;
- curl 8.7.1 (`/usr/bin/curl`): status codes, JSON echo, `--http1.0`,
  preflight, `-N` stream of 50,000 bytes, chunked upload, connection reuse
  across three URLs (`num_connects` 1, 0, 0);
- 64 concurrent keep-alive connections × 50 JSON echoes;
- graceful stop: an in-flight 2 s request completes with `connection: close`,
  an idle keep-alive connection is closed, the listener is gone, exit 0.

### Soak (`conformance/soak.sh`)

Core mode, 16 connections, a 20-request mix (healthz, JSON echo, 404,
405, captures with CORS, 4 KiB bodies, preflights, chunked bodies, 413 at the
checker's 1024 limit, a requoted capture). RSS sampled every 0.25 s with
`ps`. Pass: every response right, counters agree, graceful stop, and while
serving after warm-up (10%) the last-fifth median RSS within 2 MiB of the
first-fifth median and the slope under 64 KiB per 10,000 requests.

The peer keeps one request in flight on each connection from a single thread.
The Python client of the runs below had a thread for each connection.

Last 200,000-request run (2026-12-19 11:00, binary sha256 261247616a92…,
`target/soak-200k.log`): `requests 200000 in 14.8 s (13515/s), connections
400, errors 0`; server `accepted 401 served 190002` (preflights are answered
inside `next` and are not counted as served); stopped graceful; after
warm-up 51 samples, first-fifth median 4400 KiB, last-fifth median 4528 KiB,
growth 128 KiB, slope 7.1 KiB per 10k requests, min 4288, max 4528:
**PASS**. (Same run on the 10:13 binary: growth 384 KiB, slope 23.9, PASS.)

### Soak and memory (1,000,000 requests; 10:13 binary)

- 1M requests over 2000 connections (`target/soak-1m.log`): 0 errors, RSS
  3.4–4.2 MiB, growth 320 KiB, slope 5.7 KiB per 10k: PASS.
- 1M requests over 16 connections (`target/soak-1m-16conn.log`): 0 errors,
  RSS 4.5–5.0 MiB, growth 320 KiB: PASS.
- An earlier 1M run with a connection every 20 requests failed with client
  `EADDRNOTAVAIL` after 582K requests: the client ran out of ephemeral ports
  (TIME_WAIT); the server answered everything it received. The soak now
  replaces a connection early only when the server sends `connection: close`.
- No leak: `conformance/memory.sh` (`vmmap -summary` of the server) after 100K, 500K and 1M requests
  over 16 persistent connections shows the default malloc zone's live
  allocations constant (161 allocations, 310 KiB) while its resident size
  grows 1248K → 1440K → 1824K and its fragmentation 76% → 79% → 83%
  (regions 7 → 9 → 12). After the connections close, 113 allocations and
  99 KiB remain live. `leaks <pid>` after 20K–50K requests of each request
  kind alone: 0 leaks, 251 malloc nodes (103 KB) every time. The binary uses
  libc malloc (no mimalloc). So the slow RSS growth is allocator
  fragmentation under 8 worker threads, not retained objects. A
  single-worker comparison was not built (the dependencies were mid-edit).

## Open items (2026-12-19 11:05)

- **TLS not exercised at run time.** `open_tls` (now
  `tls_server_no_client_auth`) and `open_mtls` check and prove, but no demo
  mode serves TLS, so the TLS path of `next`/`respond`/`into_stream` has not
  run here. The services terminate TLS in nginx and do not call either.
  The `websocket` lane ran wss over tokio directly.
- **No byte comparison with a real actix binary**: expectations come from
  reading the actix sources (no cargo in this lane). Header order differs by
  design (see "Differences").
- **The niue-fi-core backend's 122 routes and the vault's full table are not
  in the demo** (the brief asked for the gateway's and Core's; the vault's
  18 routes are there for the 101 and stream cases). Porting a table is
  writing its lines in actix registration order.
- **`h1_cors` `in_list` property not restated upward.** The CORS decisions
  are made inside `next`/`respond`, whose contracts do not describe the
  header bytes written; the property holds where `h1_cors` decides, and the
  driver checks that refused origins get no `access-control-allow-origin`.
- **RSS creep over 1M requests** is allocator fragmentation (no leak); see
  "Soak and memory". Not addressed in this library.
- `Vary` merging with an existing `Vary` value and listing
  `access-control-allow-origin` in expose-any are documented differences,
  not implemented.
- Request `Content-Encoding` decompression: owner decision pending.
