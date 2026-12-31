# http1: notes

A sans-I/O HTTP/1.1 wire codec (RFC 9112, with the RFC 9110 field rules it needs) for
the Makoto HTTP server that replaces actix-web and the client that replaces reqwest in
the Niue Pay middleware. Bytes go in; spans, decisions and bytes come out. Nothing here
reads a socket, allocates except in the `vec_*` writers, or keeps state between calls
except the chunked decoder's caller-owned state array.

Status, checks and their results are at the end ("Verification").

**Behaviour change for dependants (review F3 and F4, 2026-12-19).** No public signature
changed.
- `chunked_decode` now refuses a body whose chunk-size lines (extensions and leading
  zeros included) spend more than `CHUNK_OVERHEAD_SLACK` (1024) bytes beyond 16 + 2 x
  chunk-size per chunk, carried from line to line, with the existing
  `E_CHUNK_LINE_TOO_LONG` (-35; actix_web maps it to `E_MALFORMED`, reqwest to a codec
  error). Between chunks the carried excess lives in the `C_TRAILER` slot; callers that
  rewrite only `C_READ` and `C_WRITE` (reqwest, actix_web) keep it. A caller-built state
  with `st[C_TRAILER] > 1024` before the last chunk is refused as inconsistent (-15).
  New: `pub const CHUNK_OVERHEAD_SLACK: usize = 1024`; new contract clause
  `result >= 0 ==> (st[0] <= 7 ==> st[5] <= CHUNK_OVERHEAD_SLACK)`.
- `h1_cors`: contracts strengthened (stronger `ensures`, no new `requires`); new public
  spec functions `in_list`, `element_at`, `element_below`, `bytes_agree`,
  `clear_before`, `clear_after`, `is_trim_byte`, `letter_ci`, `origin_name`,
  `no_origin_between`, `first_origin_listed`, and lemmas in `h1_cors.proof.mkt`.
  `list_contains` now refuses a value containing a comma before scanning (no element
  can contain one, so results are unchanged). `cors_preflight` / `cors_actual` find the
  Origin field with a private `find_origin` instead of `find_field(.., b"origin")`
  (same result; checked by the 101 CORS corpus cases and the fuzz run).
- `find_field`'s contract is unchanged.

## Modules and public API

All positions are `usize` offsets into the caller's buffer. Functions that can fail
return `i64`: a non-negative value is the result, a negative value an error code (list
below). Spans are written into caller arrays.

| module | items |
| --- | --- |
| `h1_bytes` | byte-class tables `TCHAR`, `FIELD_BYTE`, `TARGET_BYTE`, `HEX`; `ascii_lower`, `eq_ignore_case`; spec fns `digits`, `dec`, `lower`, `span_eq_ci` |
| `h1_head` | `line_end` (one CRLF line), `parse_fields` (a field section); error codes and slot constants |
| `h1_request` | `parse_request_head(data, max_head, max_line, max_fields, head, fields)` |
| `h1_response` | `parse_response_head(data, max_head, max_line, max_fields, head, fields)` |
| `h1_fields` | `find_field`, `single_field`, `list_has_token`, `fields_have_token`, `media_type`, `content_type_is`, `content_type_is_json`, `bearer_token`, `authorization_parts`, `host_valid`, `request_host` |
| `h1_framing` | `content_length`, `request_body`, `response_body`, `keep_alive`, `expects_continue` |
| `h1_chunked` | `chunked_start`, `chunked_decode` (incremental, in place); `CHUNK_OVERHEAD_SLACK` |
| `h1_target` | `path_end`, `target_form`, `pct_decode`, `query_param`, `route_match` |
| `h1_writer` | fixed buffer: `write_decimal`, `write_status_line`, `write_field`, `finish_response`, `write_request_line`, `finish_request`, `write_chunk`, `write_last_chunk`; growable: `vec_put`, `vec_status_line`, `vec_field`, `vec_finish_response`, `vec_request_line`, `vec_finish_request`, `vec_chunk` |
| `h1_cors` | `cors_origin_allowed`, `cors_preflight`, `cors_actual`, `write_cors_preflight`, `write_cors_actual`; spec fns `in_list`, `first_origin_listed`, `origin_name`, `no_origin_between` and their helpers |

### Head parsers

`parse_request_head` returns the head length (> 0) when the head is complete, 0 when
more bytes are needed, or an error. `head` gets six slots:
`[method_start, method_end, target_start, target_end, minor, field_count]`; `fields` gets
four slots per field: `[name_start, name_end, value_start, value_end]`, the value trimmed
of OWS. `parse_response_head` fills `[status, 0, reason_start, reason_end, minor,
field_count]`.

Limits are parameters: `max_head` (total head bytes, including the final CRLF),
`max_line` (bytes of one line, excluding CRLF), `max_fields` (also capped by
`fields.len() / 4`). Once `max_head` bytes are buffered without a complete head the
result is `E_HEAD_TOO_LARGE` instead of 0, so a caller never waits forever.

Proved for every call (`h1_request.spec.mkt`, `h1_response.spec.mkt`): result is at most
`data.len()` and `max_head`; a positive result has `method_end > method_start`, the
spans in order, `head[3] + 10 < result`, `minor <= 1`, `count <= max_fields` and
`4 * count <= fields.len()`. Memory and arithmetic safety are proved for all code.

Strictness (each is a deliberate refusal; the code is in brackets):

- bare LF anywhere in the head (`E_BARE_LF` -4), CR not followed by LF (`E_BARE_CR` -5);
- NUL and other control bytes except HTAB in any line (`E_CTL` -6);
- obs-fold: a field line starting with SP or HTAB (`E_OBS_FOLD` -11);
- whitespace or any non-token byte between the field name and the colon, empty names
  (`E_FIELD_NAME` -12);
- method not a token or not followed by exactly one SP (`E_METHOD` -7); target empty,
  containing a byte outside RFC 3986 `pchar / "/" / "?"` and gen/sub-delims (no `#`, no
  space, no obs-text), or not followed by one SP (`E_TARGET` -8);
- version not exactly `HTTP/d.d` (`E_VERSION` -9), or other than 1.0 and 1.1
  (`E_VERSION_UNSUPPORTED` -10);
- response status not three digits in 100..=599 (`E_STATUS` -13); the SP after the
  status code is required even with an empty reason;
- requests may be preceded by empty lines (RFC 9112 §2.2 "SHOULD ignore at least one
  empty line"); responses may not.

httparse (used by actix) accepts bare LF line endings and some of the bytes above; this
codec does not. That is stricter than actix and intended (request smuggling).

### Body framing (`h1_framing`)

`request_body` walks the fields in order and returns `BODY_NONE` 0, `BODY_LENGTH` 1
(length in `length[0]`, at most `max_body`), `BODY_CHUNKED` 2, or the first error:

- Content-Length must be `1*DIGIT` and fit in u64 (`E_CONTENT_LENGTH` -20); no sign, no
  list, no spaces inside, and at most 64 digits, so that leading zeros cannot make a
  checked build evaluate the decimal model without bound. Repeated Content-Length fields must have equal values
  (`E_CL_CONFLICT` -21); `5` and `05` are equal (same decimal value).
- Transfer-Encoding is refused in HTTP/1.0 and when it appears in more than one field
  line (`E_TRANSFER_ENCODING` -22). Its value must be exactly `chunked`, ignoring case
  (`E_TE_UNSUPPORTED` -23, answer 501): no lists, no `gzip, chunked`, no `identity`.
- Both Content-Length and Transfer-Encoding: `E_CL_AND_TE` -24 (RFC 9112 §6.3 allows a
  server to process this as chunked; refusing closes CL.TE/TE.CL smuggling).
- A declared length above `max_body`: `E_BODY_TOO_LARGE` -25 (413) before any body byte
  is read.

`content_length` is proved to return exactly the decimal value of the digits
(`out[0] == dec(data, s, e)`).

`response_body` additionally returns `BODY_NONE` for HEAD responses and 1xx, 204 and 304
without looking at any field, and `BODY_CLOSE` 3 when neither field is present.
`keep_alive` is HTTP/1.1 unless a Connection field lists `close`; HTTP/1.0 only with
`keep-alive` and no `close`. `expects_continue` looks for `100-continue` in Expect.

### Chunked decoder (`h1_chunked`)

`chunked_decode(st, buf, end, max_body, max_line, max_trailer)` decodes `buf[st[1]..end)`
in place (data bytes are moved down to `st[2]`), so the caller appends received bytes
after `end` and calls again. Results: 1 complete (`st[1]` is just past the final CRLF;
bytes after it belong to the next message), 0 need more (`st[1] == end`), or an error.
The state is six `usize`s (`chunked_start` zeroes them); an inconsistent state is refused
(-15) instead of trusted.

Rules: chunk size is 1*HEXDIG, overflow-checked (`E_CHUNK_OVERFLOW` -31); a size above
the remaining budget `max_body - decoded` is `E_BODY_TOO_LARGE` before any data byte is
copied; leading zeros are allowed but count toward `max_line` (`E_CHUNK_LINE_TOO_LONG` -35); after the size: OWS
then `;` then extension bytes (field-content), all skipped (`E_CHUNK_EXT` -32); bare LF
or CR anywhere is refused; the CRLF after data is checked (`E_CHUNK_DELIMITER` -33);
trailer fields are validated (token name, `:`, field-content) and discarded, and their
total size is bounded by `max_trailer` (`E_TRAILER` -34). Overhead bound (review F3,
Go's CVE-2023-39326 rule): each size line may spend 16 bytes plus twice its chunk's
size; the excess is carried and a body whose excess passes `CHUNK_OVERHEAD_SLACK`
(1024) is `E_CHUNK_LINE_TOO_LONG`, so the wire bytes of a body are at most about
1024 + 23 x decoded (trailers aside) instead of `max_line` x decoded. Proved: on success
`st[2] <= st[1] <= end <= buf.len()` and `st[2] <= max_body`; result 1 implies the done
phase, result 0 implies `st[1] == end`; the carried excess never passes the slack.

### Field utilities (`h1_fields`)

- `find_field` / `single_field`: case-insensitive name lookup (name given lower-case).
- `list_has_token`: comma-separated list, elements trimmed of SP/HTAB, empty elements
  skipped, case-insensitive.
- `media_type`: strict `type "/" subtype *( OWS ";" OWS [ token "=" ( token /
  quoted-string ) ] )`; trailing whitespace without `;` is refused.
  `content_type_is_json` accepts subtype `json` or a subtype ending in `+json`, of any
  type, which is actix-web's `JsonConfig` default check (actix answers 415 otherwise).
- `bearer_token`: exactly `Bearer ` (case-sensitive, one SP) and a non-empty token of
  visible ASCII, which is `exact_bearer_token` in niue-core/src/workload_auth.rs and
  niue-fi-core workload_auth.rs applied after `HeaderValue::to_str`; also
  operator-gateway `verify_operator_bearer` minus its weaker trim rule. Callers must also
  require exactly one Authorization field (`single_field`), as all three services do.
- `authorization_parts`: niue-fi-core auth.rs `split_ascii_whitespace` form: exactly two
  parts (scheme, token); the caller compares the scheme case-insensitively with `bearer`
  or `dpop` and limits the token to 16 384 bytes.
- `host_valid` / `request_host` (RFC 9112 §3.2): HTTP/1.1 needs exactly one valid Host
  (`E_HOST` -26 otherwise, 400); HTTP/1.0 may omit it. Host is a bracketed IPv6 literal
  (hex, `:`, `.`) or a reg-name (unreserved, sub-delims, `%HH`, possibly empty), then an
  optional `:` with 1 to 5 digits up to 65535. Userinfo (`@`) and paths are refused.

### Targets (`h1_target`)

`path_end` splits path and query at the first `?`. `target_form` classifies origin,
absolute, authority and asterisk forms. `pct_decode` decodes `%HH` (malformed escape:
`E_PCT` -40), optionally maps `+` to SP (form encoding), and refuses a decoded `/`
(`E_PCT_SLASH` -41) or decoded control byte (`E_PCT_CTL` -42) unless allowed; `E_OUT` -43
when the output buffer is too small. `query_param` counts pairs whose form-decoded name
equals the given name, returns the raw value span of the first, and refuses a malformed
escape in any name (`serde_urlencoded`, used by actix `Query`, decodes leniently; this
is stricter). `route_match` matches the raw path against a pattern such as
`/redemptions/{operation_id}/maker`: each `{name}` captures one non-empty segment (-2
when `caps` is too short). A malformed `{` part (no `}`, empty name, not followed by `/`
or the end) is reported (-15) when matching reaches it, not before: patterns are
constants, so test each once. The caller percent-decodes captures (actix's router decodes `%2F` differently per setting;
deciding per route is left to the server).

### Writers (`h1_writer`)

Fixed-buffer writers write at `out[pos..)` and return the new end or `E_WRITE_SPACE`
-50 (and refuse bad input: `E_WRITE_STATUS` -51, `E_WRITE_NAME` -52, `E_WRITE_VALUE` -53
for CR, LF, NUL, other controls or leading/trailing whitespace in a value, so header
injection is impossible through this API; `E_WRITE_BODY` -54 for a body on 1xx/204/304;
`E_WRITE_METHOD` -55; `E_WRITE_TARGET` -56). Proved:

- `write_decimal`: the digits written denote `n` and occupy exactly `width(n)` bytes.
- `finish_response` (and `finish_request` with a body): writes
  `content-length: <digits>\r\n\r\n<body>`; the digits are proved to denote
  `body.len()` and the body bytes are proved to be the last `body.len()` bytes written.
  Content-Length equals the body length by proof, not by test.
- `write_field`: `result == pos + name.len() + value.len() + 4`.
- `write_status_line` uses the http crate's reason phrases (for example 413 "Payload Too
  Large", 422 "Unprocessable Entity"); unknown codes get an empty reason.
- `write_chunk` writes lower-case hex sizes and checks the whole chunk fits before
  writing anything; empty data writes nothing (a zero chunk would end the body);
  `write_last_chunk` writes `0\r\n\r\n`. The other fixed-buffer writers may leave a
  partial line in `out` when they return `E_WRITE_SPACE`; the returned position is what
  counts.

Vec writers: see "Contracts dropped or weakened".

### CORS (`h1_cors`)

Mirrors actix-cors 0.7.2 as the services use it (source read from the local cargo
registry):

- Preflight = method exactly `OPTIONS` and an Access-Control-Request-Method field (first
  one) whose value is a token (`is_request_preflight`). Anything else is an actual
  request, even `OPTIONS` without that field.
- Preflight checks in actix order: origin (missing: `E_CORS_MISSING_ORIGIN` -60; not in
  the allow-list: `E_CORS_ORIGIN_NOT_ALLOWED` -61; skipped when any origin is allowed),
  method (exact, case-sensitive match in the allow-list: `E_CORS_METHOD_NOT_ALLOWED`
  -63), headers when not "any header" (value not visible ASCII/HTAB, an empty or
  non-token element: `E_CORS_BAD_HEADERS` -64; a name outside the allow-list, compared
  case-insensitively: `E_CORS_HEADERS_NOT_ALLOWED` -65). actix answers each with 400.
- Preflight response fields: Access-Control-Allow-Origin echoing the first Origin (when
  present), Allow-Methods, Allow-Headers (echo of the request list with any-header, else
  the configured list), Allow-Credentials, Max-Age, Vary.
- Actual requests are never refused (block_on_origin_mismatch is false in 0.7): an allowed
  Origin is echoed; Expose-Headers, Allow-Credentials and Vary are always written.
- Origins match byte for byte (actix compares `HeaderValue`s); the allow-list is
  comma-separated and trimmed, as `CORS_ALLOW_ORIGINS` is parsed by `build_cors`.
- The lists of allowed origins and methods hold at most `MAX_LIST` (1,000) bytes each; a
  longer list allows nothing (actix has no limit). `in_list` recurses once a byte of the
  list, regular builds evaluate it for every allowed origin or method, and a model may
  recurse 1,023 deep, so before the limit such a request ended the process. The caller
  gets no other sign that a list is too long: compare its length with
  `h1_cors::MAX_LIST` where it is set (`aw_config::check` does).
- Only the first `MAX_FIELDS` (256) header fields are searched for Origin, for the same
  reason; a later Origin counts as missing.
- Proved (review F4): `cors_origin_allowed` without `any_origin` returns true only when
  `in_list(origins, data, s, e)`; `CORS_PREFLIGHT_OK` without `any_origin` implies
  `first_origin_listed` (the first Origin field's value is on the list); a non-negative
  `cors_actual` names the first Origin field (`origin_name`, `no_origin_between`) and,
  without `any_origin`, its value is on the list. Only this direction (allowed implies
  listed) is proved; "listed implies allowed" is covered by the corpus.

Differences from actix to know when wiring the server:

- actix bakes Allow-Methods from a `HashSet`, so its order varies; the configured list is
  written verbatim here.
- `expose_any_header()` makes actix list every response header name. Pass the list the
  service actually sends as `expose`.
- `add_vary_header` appends to an existing Vary value; `write_cors_*` writes a separate
  Vary field line, which RFC 9110 §5.3 treats as the same list.
- `Cors::permissive()` (kyc-vault dev mode) allows every method; pass every method the
  service routes in `methods`.

## Service settings to reproduce (actix defaults and explicit config)

Versions: actix-web 4.15.0, actix-http 3.18.12 (operator-gateway 3.13.6), actix-cors
0.7.2, reqwest 0.12.28 / 0.13.5, httparse 1.10.1.

actix defaults (no service overrides them; `HttpServer::new` with `bind` only):

| setting | value | source |
| --- | --- | --- |
| max header fields | 96 (`MAX_HEADERS`) | actix-http h1/decoder.rs |
| max head buffer | 131 072 bytes (`MAX_BUFFER_SIZE`); no separate line limit | actix-http h1/dispatcher.rs |
| keep-alive | 5 s | actix-http config |
| client request timeout (head) | 5 s | HttpServer |
| client disconnect timeout | 1 s (HttpServer) | HttpServer |
| pipelined messages | 16 | dispatcher |
| backlog | 1024 | HttpServer |
| max connections | 25 600 per worker | actix-server |
| workers | available parallelism | actix-server |
| graceful shutdown | 30 s | actix-server |
| `JsonConfig` default limit | 2 097 152 bytes (2 MiB); 413 on overflow, 415 on content type | actix-web |
| `PayloadConfig` default limit | 262 144 bytes (256 KiB) | actix-web |

Suggested http1 parameters to match: `max_head = 131072`, `max_fields = 96`,
`max_line = 8192` (actix has no per-line limit; 8 KiB is the common proxy limit and is
stricter), chunk `max_line = 4096`, `max_trailer = 8192`, `max_body` per route below.

Per service (explicit configuration):

- niue-core (src/main.rs): CORS from env: `CORS_ALLOW_ANY_ORIGIN` true: any origin,
  methods GET, POST, PUT, PATCH, DELETE, OPTIONS, any header, expose any header, max-age
  3600, no credentials; else `CORS_ALLOW_ORIGINS` (comma list, trimmed, empty elements
  dropped): empty: `Cors::default()` (every preflight refused); otherwise the same
  methods/headers/expose/max-age with those origins. Middleware order: CORS, metrics,
  logger. JSON limits: `/redemptions/{operation_id}/maker` 16 384;
  `/redemptions/{operation_id}/checker` 1024;
  `/redemptions/{operation_id}/verification-receipt` 1024;
  `/validation-fee/verification-receipt` 1024; everything else the 2 MiB default.
  Payload limits: native browser routes 262 144 (`custody::MAX_ORIGINAL`); kagemusha
  issuer `MAX_HTTP_BODY_BYTES` (base64 sizes of prekey dispatch and request plus 4096);
  kagemusha time anchor 4096 (institutional) and 256 (`MAX_HTTP_BODY_BYTES`).
- operator-gateway (src/main.rs): CORS one origin (the portal origin), methods GET,
  POST, PUT, OPTIONS, headers authorization, content-type, x-request-id,
  x-correlation-id, idempotency-key, max-age 600, no credentials, no expose. JSON limit
  8192 with errors mapped to 400 `INVALID_REQUEST` (not 413/415); `PayloadConfig` 8192.
- niue-fi-core backend (src/main.rs): CORS identical to niue-core. JSON limit 16 384 for
  online device recovery (`MAX_WIRE_BYTES`); payload limits: kagemusha issuer
  `ENROLLMENT_HTTP_MAX`, time anchor 256.
- kyc-vault (src/main.rs): CORS: any origin: `Cors::permissive()` (all origins echoed,
  all methods, all headers, credentials, max-age 3600); empty list: `Cors::default()`;
  else methods GET, POST, OPTIONS, any header, expose any, max-age 3600. Default headers
  on every response: `Cache-Control: no-store`, `Pragma: no-cache`,
  `X-Content-Type-Options: nosniff`, `Referrer-Policy: no-referrer`. Query errors: 400
  `INVALID_QUERY`. Bodies via `to_bytes_limited(MAX_BODY_BYTES)`, default 25 MiB, env
  `MAX_BODY_BYTES`; documents in 64 KiB chunks. One websocket route
  (`/v1/kyc/submissions/me/status/ws`) is outside this codec (upgrade not implemented).

## Contracts dropped or weakened (checker limits)

1. Field spans in the head parsers. Wanted: `forall k < 4 * count: fields[k] <= result`
   (every span inside the head) and per-field `name_start < name_end <= value_start <=
   value_end`. A loop that writes four array slots per iteration with that quantified
   invariant fails with "native proof limit: number of branches" even in a 25-line
   probe (a `;`-splitter writing `fields[4c..4c+4]` with invariant
   `forall |k in 0..4 * count| fields[k] <= pos`). What is proved instead: the count is
   bounded by the array and `max_fields`, and every access is in bounds; the span facts
   are checked at run time by the differential corpus and fuzzing. Consumers
   (`find_field`, `request_body`, ...) re-check each span against `data.len()` before
   use and return -15 for a bad one, so a wrong span can never cause an out-of-bounds
   read.
2. `bearer_token` proves soundness only: a non-negative result implies the exact
   `Bearer <visible ASCII>` shape (`exact_bearer`). Completeness (the shape implies a
   non-negative result) failed on branch limits; it is covered by the corpus.
3. Vec writers. `vec_extend_from_slice` requires `len + s.len() <= cap`; after one
   extend the checker loses the capacity fact ("unsupported record or enum expression"),
   `vec_truncate` has no trusted contract in std::intrinsics, and the length of a
   `concat` is not derivable. So multi-part `vec_*` writers append part by part, each
   part with its own reservation, and on allocation failure `out` may keep the parts
   already appended (the caller discards the buffer; a server answers by closing the
   connection). `vec_put` and `vec_status_line` stay all-or-nothing. Byte equality of
   Vec and fixed-buffer output is checked by the writer corpus (mode 1 vs mode 0).
4. CORS writers write into fixed buffers (prove `pos + 77 <= result`, the Vary line)
   rather than Vec for the same reason.

## Gaps against the Rust crates

- No HTTP/1.1 Upgrade / websocket handshake (kyc-vault's status websocket).
- No `Expect: 100-continue` response writer beyond the decision (`expects_continue`);
  the server writes `HTTP/1.1 100 Continue\r\n\r\n` itself.
- No content codings (gzip); actix does not enable them in these services either.
- No absolute-form proxy handling; `target_form` reports it and the server should
  answer 400 for anything but origin-form (and `*` for OPTIONS).
- Response trailers are validated and discarded, not returned.
- `route_match` does not percent-decode captures; callers use `pct_decode`.

## Verification

Commands are run from `/Users/takemiyamakoto/soramitsudev/makoto` with
`K=target/head-d5d61bd/kamotsu` (the frozen compiler):

- `$K --package libraries/http1 check`
- `$K --package libraries/http1 test --native`
- `$K --package libraries/http1/conformance check` and `build` (checked native harness
  at `conformance/target/debug/http1_conformance`; a fault exits 101..106)
- `sh libraries/http1/conformance/test.sh`: the hand-written corpus and 20000 random calls
  against the independent Makoto reference in `conformance/reference/` (written from the RFC
  grammars and the actix-cors source, not from the library), then calls and lines that
  must be refused. Both programs are built with their contracts checked. `BIN` selects the
  tools (default `target/toolchain`), and `SANITIZE=1` adds the address and undefined
  behavior sanitizers.
- `sh libraries/http1/conformance/test.sh SEED CASES`: random and mutated calls for every
  operation with another seed; the lines must agree one for one.

The reference, corpus and fuzzer replace `corpus.py`, `fuzz.py`, `harness.py` and
`reference.py` (last at revision 924fb0a69). Their calls and expected lines were
byte-identical for the corpus and for 20000 cases with each of the seeds 1, 2 and 3.
`test.sh` pins the SHA-256 of both for the corpus and for seed 1.

Last run (2026-12-19, frozen compiler head-d5d61bd, after the review F3/F4 fixes; the
2026-12-18 figures are in brackets):

| command | result |
| --- | --- |
| `$K --package libraries/http1 check` | passed: 2832 obligations, 106 functions, 25 spec functions, 14 lemmas, 146 examples, nothing open [2553, 100, 14, 5, 139] |
| `$K --package libraries/http1 test --native` | 149 of 149 tests and examples passed in the interpreter; 149 agree natively, 0 disagree [142] |
| `$K --package libraries/http1/conformance build` | proof replay accepted 3073 obligations; linked `conformance/target/debug/http1_conformance` (checked build) [check: 2794] |
| corpus (then `corpus.py`) | 530 agree, 0 disagree, harness exit 0 (request heads 66, response heads 28, request messages 85, response messages 14, field values 47, targets 43, writer 91, CORS 101, chunked split 55) [505] |
| fuzzer (then `fuzz.py`), 200000 cases with each of the seeds 1 to 5 | 1 000 000 cases, 0 disagree, 0 faulting batches (every batch exited 0) |
| `python3.12 ../REVIEW/protocols/http1/smuggle.py` | 0 contradicting cases of 84 |
| `python3.12 ../REVIEW/protocols/http1/chunk_ext.py` | 0 amplified bodies accepted (exit 0) [3 accepted, exit 1] |
| `python3.12 ../REVIEW/protocols/http1/lane-fixes/chunk_overhead_bound.py` | 784 bodies: 200 accepted within the bound, 584 refused with -35, 0 violations |

The corpus covers CL.TE, TE.CL, TE.TE, duplicate and conflicting Content-Length,
chunk-size overflow and u64-max sizes, obfuscated Transfer-Encoding, header injection
through CR/LF in field values (parser and writer), bare LF/CR, obs-fold, NUL bytes,
Host rules, keep-alive, writer round trips through both parsers (fixed and Vec
writers, every reason-phrase class), CORS for the four service configurations plus a
credentials variant, and chunked decoding fed 1, 2, 3, 7 and 1000 bytes at a time.

The comparison is not vacuous: planting a CL+TE leniency in the reference makes the two
smuggling cases disagree (checked once by hand, not part of the scripts).

Not verified here: behaviour on a real socket (no server exists yet), performance, and
interoperability with real clients; the reference encodes the same strictness choices as
the code, so a shared misreading of the RFC would not show up as a disagreement.

## Review findings

Findings from `../REVIEW/protocols/REPORT.md` (protocol security review). Logs of the
runs below are in `../REVIEW/protocols/http1/lane-fixes/` and
`../REVIEW/protocols/cors_contract_probe_after/`.

### F3 (low): chunked overhead amplification — closed

Finding: each chunk-size line was bounded by `max_line` and the decoded bytes by
`max_body`, but nothing bounded wire bytes per decoded byte, so a body limit B admitted
about B x `max_line` wire bytes (4 GiB of size lines for a 1 MiB body with the services'
4 KiB line limit): chunk-extension floods, leading-zero floods, and a long extension on
the last chunk.

Fix (`src/h1_chunked.mkt`): Go's net/http rule (CVE-2023-39326). When a size line ends,
its bytes are charged against an allowance of 16 + 2 x chunk-size; the excess is
carried (never below 0) to the next line in the `C_TRAILER` slot, which is otherwise
unused before the last chunk; an excess above `CHUNK_OVERHEAD_SLACK` (1024) is
`E_CHUNK_LINE_TOO_LONG`. A private `excess_after` does the arithmetic without overflow
(`requires spent <= 2^33`). For an accepted body, size-line bytes <= 1024 + 16 x
(chunks + 1) + 2 x decoded, so wire bytes <= about 1024 + 23 x decoded (trailers aside;
they keep their own `max_trailer`). Plain one-byte chunks (`1\r\nA\r\n`, 6 wire bytes
per byte) and fixed-width sizes (`00000001`) stay accepted. Proved: the new clause
`result >= 0 ==> (st[0] <= 7 ==> st[5] <= CHUNK_OVERHEAD_SLACK)`, memory and arithmetic
safety of the new code. The reference applies the same rule, so the corpus
and fuzz compare the Makoto decoder with an independent implementation of it.

Tested:
- Reproduction `../REVIEW/protocols/http1/chunk_ext.py` before: exit 1, 3 amplified
  bodies accepted (61,310 and 61,295 wire bytes for 15 decoded bytes; 3,012 for 1).
  After: exit 0, all three refused with -35, the control (15 one-byte chunks) still
  accepted.
- `lane-fixes/chunk_overhead_bound.py` (new): 784 bodies over chunk sizes 1..1024,
  extensions and leading zeros 0..4000 bytes and last-chunk extensions 0..1041: every
  accepted body keeps the bound (worst 23.3 wire bytes per decoded byte for decoded >=
  64), every body over the slack is refused with -35.
- Corpus: 10 new request-body cases (both floods, the 3,000-byte last-chunk extension,
  the slack boundary at 1,040/1,041-byte lines, ten vs eleven 100-byte excesses, a large
  chunk paying the excess back, fixed-width sizes, 2,000 one-byte chunks) and 3 new
  split bodies fed 1, 2, 3, 7 and 1000 bytes at a time (the carried excess survives every
  split). 530 agree.
- Smuggling corpus 84/84, fuzz 1,000,000 cases, `test --native` 149/149 (see
  "Verification").

### F4 (low, proof strength): CORS contracts lacked the allow-list property — closed

Finding: the proved contracts of `cors_origin_allowed`, `cors_preflight` and
`cors_actual` did not say that an allowed result implies the origin is on the
allow-list; mutants allowing every origin passed `check` with the same `ensures`
(`../REVIEW/protocols/cors_contract_probe`).

Fix (`src/h1_cors.spec.mkt`, `src/h1_cors.mkt`, new `src/h1_cors.proof.mkt`):
- `in_list(list, data, s, e)`: `data[s..e)` has no comma and some position `a` holds a
  whole trimmed element equal to it (`element_at`: non-trimmed first and last byte,
  only trimmed bytes back to the previous comma and on to the next, `bytes_agree`).
  The prover introduces no existential quantifiers and refuses nested ones, so "some
  position" is `element_below`, a bounded disjunction unrolled by recursion, and the
  boundary and agreement facts are recursive predicates with one-step lemmas.
- `cors_origin_allowed`: `!any_origin && result ==> in_list(origins, data, s, e)`.
- `cors_preflight`: `result == CORS_PREFLIGHT_OK && !any_origin ==>
  first_origin_listed(origins, data, fields, count, 0)` (the first field named Origin,
  case-insensitively, has a listed value), via a private `origin_gate`.
- `cors_actual`: a non-negative result names an Origin field (`origin_name`), no earlier
  field is one (`no_origin_between`), and without `any_origin` its value is `in_list`
  (also stated as `first_origin_listed`).
- Seven new examples, three of them negative ones the contract itself forbids
  (`cors_origin_allowed` of an origin not on the list and of a prefix of an element;
  `cors_actual` and `cors_preflight` echoing or approving origin `b` against list `a`).
- Not proved: the converse (on the list implies allowed); the corpus covers it.

Tested:
- `check` passes with the new clauses (2832 obligations, 25 spec functions, 14 lemmas).
- `../REVIEW/protocols/cors_contract_probe_after` (new): the review's three mutants under
  the new contracts: `check` refuses with open obligations on
  `mutant_origin_allowed` clause 3, `mutant_preflight` clause 3 and `mutant_actual`
  clauses 3 and 5 (`check.log` there). The review's original probe still passes because
  it carries the old `ensures`; it shows the old contract, not the library.
- CORS corpus 101/101 and the fuzz run (which includes CORS records) agree with the
  reference after the `find_origin` / `origin_gate` restructuring.
