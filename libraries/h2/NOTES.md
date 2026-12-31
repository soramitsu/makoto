# h2: HTTP/2 client protocol core for Makoto 0.2

A sans-I/O HTTP/2 client (RFC 9113) with HPACK (RFC 7541), written for the Kasumi gRPC
connection (HTTP/2 over TLS 1.3 with mutual authentication, ALPN `h2`). It does no I/O:
the caller moves octets between a socket and the engine. The socket driver, TLS and
gRPC framing belong to a later lane.

## Status

Finished for the scope of this lane (frame codec, HPACK, client connection engine):

- `$K --package . check` passes with nothing open: 128 functions, 11 spec functions,
  95 examples, 2375 proof obligations replayed (makoto-linear/4). Modules `h2_frame`, `flow`,
  `huffman`, `hpack`, `conn`.
- `$K --package . test --native`: the 95 examples agree between interpreter and native
  code; the interpreter runs 95 of 95 tests and examples with no stated-versus-observed differences.
- Differential conformance against an independent Python reference (stdlib only), engine
  scenario and randomized-session tests, and interop with real peers (curl/nghttp2 as a
  client, Node's http2 module, built on nghttp2, as a server over h2c and over TLS 1.3
  with client certificates) all pass; counts below.

Not done here: socket/TLS driver, gRPC message framing and status mapping (see "What
gRPC needs"), timers. The `tonic` client now consumes the connection engine.

## Composition with Norito, 2026-12-20

The frame codec is now `h2_frame`. Norito keeps `frame`. Only the two
codec filenames, library module list and qualified uses in the connection
engine and conformance harness changed. No other module changed names.
The previous K0003 in `core_fees/store_io` no longer occurs and the
services module scan reports only the expected rejection fixtures.

Re-ran the nine commands under “Conformance and interop” below with
`XDG_CACHE_HOME="$PWD/target/xdg-cache"`, the frozen 0.2 compiler, and
outbound connections restricted to loopback. All 2,375 obligations and
95 native examples passed. The tables matched. The independent comparison
reported 3,941 agreements and the engine reported 2,406 passes. Loopback
interop passed 27 curl checks, 65 cleartext Node checks and 67 Node checks
using ephemeral TLS credentials. No external peer was used.

## Modules and public API

All state is in values the caller owns. Every `pub fn` has a contract in
`src/<module>.spec.mkt` with at least one proved positive and one proved negative example.

- `h2_frame`: RFC 9113 §4 and §6 frame codec.
  Constants for frame types, flags, error codes, SETTINGS identifiers, `PREFACE`.
  `read_head(buf, at) -> Option<Head>` (9-octet header), `data_body` and `headers_body`
  (padding and priority removed exactly; `Body { ok, code, start, end, dep }` with the
  RFC error code on failure), `be16`, `be31`, `be32`, `put_be32`, `write_head`,
  `write_empty`, `write_ping`, `write_window_update`, `write_rst`, `write_goaway`,
  `write_data(out, at, stream, data, start, n, end_stream, max_frame)` (never longer than
  `max_frame`).
- `flow`: window arithmetic (RFC 9113 §6.9). `credit` (WINDOW_UPDATE; overflow above
  2^31-1 reported), `debit` (received DATA; never below zero), `shift`
  (SETTINGS_INITIAL_WINDOW_SIZE change; result within ±(2^31-1) or reported), `sendable`
  (octets that may be sent now), `refill` (WINDOW_UPDATE once half a window is used).
- `huffman`: RFC 7541 Appendix B. `decode(src, out, at, lim) -> Option<usize>` (full
  canonical table; rejects EOS, padding longer than 7 bits and padding that is not all
  ones), `encode`, `encoded_len`.
- `hpack`: RFC 7541. `Table` (dynamic table in a fixed 4096-octet ring, 128 entries),
  `new_table(limit)`, `decode_int`, `encode_int`, `decode_string`,
  `decode_block(t, block, out, at, max_list) -> Block` (writes a field list; size updates
  only at the start of a block and never above the limit; header list size bounded by
  `max_list` with the RFC 9113 accounting of 32 octets per field),
  `encode_block(list, start, end, out, at, huffman, zero_table)` (static-table references
  and literals without indexing, Huffman where shorter, optional size update to zero),
  `field_at`, `put_field`, `table_size`, `table_len`, `table_entry`.
  A field list is a sequence of `name_len:u16be value_len:u16be name value`.
  `Table`'s fields are `pub` so that `conn`'s specification can name a table value
  (`hpack::table_ok(c.table)`, the `fresh()` literal); every operation still requires the
  invariant. `encode_block` of an empty list without `zero_table` returns 0, which reads
  as "nothing written"; `conn::request` never sends an empty list (it requires the
  pseudo-header fields).
- `conn`: the client connection engine.
  - `client(stream_window, conn_window, max_list) -> Conn`; push is disabled in the
    client SETTINGS.
  - `step(c, input, start, end, fields) -> Event`: handles the next complete frame of
    `input[start..end)`. Event kinds: `EV_NEED_MORE`, `EV_NONE`, `EV_HEADERS`,
    `EV_TRAILERS`, `EV_DATA` (payload is `input[start..end)`), `EV_RESET`, `EV_GOAWAY`,
    `EV_SETTINGS`, `EV_WINDOW`, `EV_PONG`, `EV_STREAM_ERROR`, `EV_CONN_ERROR`,
    `EV_CLOSED`, `EV_FLUSH` (replies are queued to their bound: flush, then call again).
    Header fields are decoded into the caller's `fields` buffer (pass at least `max_list`
    octets).
  - `flush(c, out, at) -> usize`: preface and SETTINGS first, then SETTINGS ACKs, PING
    replies, our PING, WINDOW_UPDATEs, RST_STREAMs, GOAWAY. What does not fit stays queued.
  - `request(c, list, start, end, end_stream, out, at) -> Sent`: validates the request
    fields, opens the next odd stream and writes HEADERS and CONTINUATION frames within
    the peer's SETTINGS_MAX_FRAME_SIZE (dynamic table size update to zero in the first
    block, so the peer's decoder table stays empty).
  - `send_data(c, stream, data, start, end, end_stream, out, at) -> Sent`: one DATA frame
    within both send windows, the peer's maximum frame size and the room in `out`.
  - `reset_stream`, `goaway`, `ping`, `send_capacity`, `is_closed`.

## What is proved

`check` discharges every memory-safety (bounds), arithmetic-safety (overflow) and
functional obligation with nothing open: no `assume`, no `axiom`, no trusted lemmas.
Beyond freedom from out-of-bounds access and overflow everywhere, the contracts prove:

- **Decoders never read outside their input.** `read_head` returns a header only when
  nine octets are present; `data_body` and `headers_body` return
  `start <= body.start <= body.end <= end` or the RFC error code (PROTOCOL_ERROR for bad
  padding, FRAME_SIZE_ERROR for a short priority block); `decode_int` and
  `decode_string` advance strictly within `[at, end]`; `field_at` gives the exact layout
  of a field list entry; `be16`/`be31`/`be32` equal their specification functions.
- **Writers stay in their buffer and change nothing when they refuse.** Every
  `write_*` returns 0 and leaves the buffer as it was unless the frame fits.
- **Every DATA frame respects the peer's maximum frame size**
  (`write_data`: the length field equals `n` and `n <= max_frame`; `send_data`:
  `sent <= peer_max_frame`, `written == sent + 9`). Control frame payloads are at most 18 octets.
  HEADERS/CONTINUATION splitting (`conn::write_block`) is proved to stay in the buffer
  but its per-frame length bound is checked by conformance, not proved.
- **Window arithmetic never overflows and never passes a protocol bound unreported.**
  `credit` reports a window above 2^31-1, `shift` one outside ±(2^31-1), `debit` never
  goes below zero; `sendable` never exceeds either send window or the frame size;
  `refill` restores exactly to the target. In the engine, `conn_ok` (proved preserved by
  `step`, `flush`, `request`, `send_data`, `reset_stream`, `goaway`, `ping`) keeps the
  connection receive window in `[0, 2^31-1]` including queued credit, the connection send
  window in `[-(2^31-1), 2^31-1]`, the peer's initial window at most 2^31-1 and its frame
  size in `[16384, 2^24-1]`.
- **The dynamic table never exceeds the negotiated size.** `table_ok` (size <= max <=
  limit <= 4096, ring indices in range) holds before and after every `decode_block`, and
  the limit never changes.
- **Engine bookkeeping:** `step` consumes nothing or one whole frame (at least nine
  octets, never more than given); `EV_NEED_MORE`, `EV_CLOSED` and `EV_FLUSH` exactly
  when nothing is consumed; DATA and GOAWAY payload ranges lie inside the input; header
  field lists lie inside the caller's buffer; the header block buffer, PING, SETTINGS-ACK
  and RST queues stay within their bounds; `request` opens only odd stream identifiers and
  writes nothing when it refuses.

## Contracts dropped or weakened (and why)

- `h2_frame::write_head` ensures the length, type and flags octets but not the four stream
  octets: the full set exceeded the checker's "sequence read facts" limit. The stream
  octets are covered by the conformance tests (`frame-parse`, engine output checker).
- `huffman::decode` ensures the output bound (`n <= lim - at`, `5n <= 8 len`) but not
  functional equality with the code table; RFC 7541 C.4/C.6, 400 random encodings and
  real nghttp2 output cover it.
- `hpack::decode_block` and `encode_block` ensure memory safety, the table invariant and
  output bounds, not semantic equality with RFC 7541; covered by Appendix C and the
  randomized differential tests.
- `conn::conn_ok` keeps only what a later call needs to be safe (windows, table, block and
  queue bounds, odd next stream identifier). Other limits (`active <= 32`,
  `local_window <= 2^31-1`, `max_list <= 16384`) are re-checked at run time where used.

## Missing compared with the Rust `h2` crate (0.4)

- Server role, server push (the client refuses PUSH_PROMISE with PROTOCOL_ERROR).
- PRIORITY scheduling (frames are parsed and validated, then ignored, as RFC 9113 allows).
- Dynamic-table indexing in the encoder (it never adds entries; the size update to zero
  makes that explicit). This costs bandwidth on repeated metadata, not correctness.
- Content-length checking against the DATA received (RFC 9113 §8.1.1).
- CONNECT and extended CONNECT, `:protocol`.
- Request header blocks larger than the room the caller gives `request`; no check of
  the peer's SETTINGS_MAX_HEADER_LIST_SIZE when sending (it is recorded in the `Conn`).
- Received header blocks above 16384 octets (BLOCK_CAP) or field lists above `max_list`
  (at most 16384) end the connection with ENHANCE_YOUR_CALM.
- At most 32 concurrent streams per connection (MAX_STREAMS); more are refused with
  SEND_LIMIT. Streams above the peer's SETTINGS_MAX_CONCURRENT_STREAMS likewise.
- No timers: SETTINGS acknowledgement timeout, PING keepalive and idle timeouts are the
  driver's job (`settings_acked` and the PONG event give it what it needs).
- Graceful shutdown helpers (double GOAWAY), `Connection::poll_closed`, stream priorities,
  `RecvStream::release_capacity` (received data is released immediately).

## What gRPC needs that is not done here

- Length-prefixed message framing (1 octet compressed flag, 4 octets length) over DATA.
- Mapping of `grpc-status`, `grpc-message` (percent-decoding) and
  `grpc-status-details-bin` from trailers or trailers-only responses; HTTP status to gRPC
  code mapping when `grpc-status` is missing.
- Deadlines (`grpc-timeout`), cancellation (RST_STREAM CANCEL through `reset_stream`),
  keepalive pings with back-off on ENHANCE_YOUR_CALM "too_many_pings" GOAWAY.
- Retrying streams above a GOAWAY's last stream identifier (the engine reports the
  GOAWAY and forgets those streams without an event per stream).
- The socket and TLS 1.3 driver with ALPN `h2` and client certificates.
- Message compression (grpc-encoding) if Kasumi uses it.

## Conformance and interop

Build the self-hosted tools, then run from the repository root:

```sh
sh libraries/h2/conformance/test.sh          # HPACK, Huffman, frames and the engine
sh libraries/h2/conformance/interop/test.sh  # curl and Node on 127.0.0.1
sh libraries/h2/conformance/test.sh engine 99 200  # other random sessions
```

`BIN` selects the directory of the tools and `SANITIZE=1` adds the address and undefined
behaviour sanitizers. The library's contracts are checked while the tests run.

The reference in `conformance/common` reads and writes HPACK, Huffman codes and frames, and
the program in `conformance/src` plays the server. Neither shares code with the library.
Interop keeps `node_server.js`, because Node's nghttp2 is the peer under test, and it needs
curl, Node and OpenSSL.

| command | category | pass | fail |
|---|---|---|---|
| test.sh, `codec 7 300` | rfc7541-C (C.2.1-C.6.3, every block) | 16 | 0 |
| | hpack-decode-random | 1063 | 0 |
| | hpack-malformed-accepted / rejected | 184 / 716 | 0 |
| | hpack-encode-roundtrip / no-huffman | 300 / 162 | 0 |
| | huffman-encode / decode-valid / decode-invalid | 600 / 410 / 190 | 0 |
| | frame-parse (padding, priority, partial frames) | 300 | 0 |
| test.sh, `engine 11 200` | exchange, continuation, limits, protocol errors, stream errors, flow, control, partial | 473 | 0 |
| | random sessions (events) / client output checker | 1733 / 200 | 0 |
| `test.sh engine 99 200` | random sessions / client output checker | 1702 / 200 | 0 |
| interop/test.sh, curl 8.14.1 (nghttp2 1.69.0) | frames, 4 HPACK blocks with dynamic-table references, values | 27 | 0 |
| interop/test.sh, Node 26.15.1 (nghttp2 1.71.0) | h2c | 65 | 0 |
| | TLS 1.3, ALPN h2, client certificate verified | 67 | 0 |

`test.sh` also checks that a damaged answer to a call of the library is noticed. It pins the
SHA-256 of every call and expected answer of both default runs. The digests were taken from
`conformance/compare.py`, `engine.py`, `h2ref.py` and `rfc_vectors.py` at revision `924fb0a69`,
which this program replaced. It draws the same cases as Python's `random.Random` with the same
seed.

What the engine tests cover: preface and SETTINGS exchange with ACK; responses with
headers, DATA (padded), gRPC trailers and trailers-only responses; interim 1xx; header
blocks split over CONTINUATION (including one octet per frame) and request blocks above
the peer frame size; CONTINUATION flood (65 frames), header block above 16384 octets,
frames interleaved into a header block, frames above SETTINGS_MAX_FRAME_SIZE, 10000
PRIORITY frames, 10000 empty DATA frames, PING and SETTINGS floods (answered completely
under EV_FLUSH backpressure); 27 connection errors with their RFC codes (PUSH_PROMISE,
ENABLE_PUSH=1, window and frame-size settings out of range, bad lengths, frames on
stream 0 or idle/even streams, bad HPACK, bad padding, flow-control violations) each
followed by GOAWAY with that code; 20 stream errors with RST_STREAM (malformed response
fields, trailers rules, DATA before headers or after END_STREAM, window overflow, self
dependency); connection and stream flow control both ways including
SETTINGS_INITIAL_WINDOW_SIZE shifts below zero; PING round trips; RST_STREAM both ways
and frames arriving for reset streams; GOAWAY with streams above the last identifier;
SETTINGS_MAX_CONCURRENT_STREAMS and the 32-slot bound; refused requests; one-octet input
feeding. Random sessions interleave up to 8 concurrent streams with uploads, randomly
indexed/Huffman-coded server header blocks, CONTINUATION splits, padding, PING,
PRIORITY, unknown frame types and WINDOW_UPDATEs, fed in random chunk sizes; every event
is predicted and every client octet checked. A mutation run (expectations deliberately
altered) was reported as failures, so the comparison is not vacuous.

Interop covers 8 concurrent gRPC-style echo calls with up to 20 KB bodies and up to
3000-octet metadata, a 1,000,000-octet response (needs the engine's WINDOW_UPDATEs), a
300,000-octet upload (needs the server's), server RST_STREAM CANCEL, server PING,
server SETTINGS change (initial window 100000, frame size 20000, then frames above 16384
are sent and accepted), our PING, a trailers-only gRPC error, server GOAWAY; nghttp2
decoded all 16 request header blocks exactly as sent and reported no protocol error.

The Huffman code lengths were transcribed from the Rust `h2` crate's table and checked
independently: the code is canonical, its Kraft sum is exactly 1, the RFC 7541 C.4 and
C.6 vectors decode, and real nghttp2 output decodes. The Makoto program in
[`../generators/h2`](../generators/h2/README.md) writes the tables. On 2026-12-30 it
replaced a Python generator after matching its output byte for byte. Its test pins the digests of that output.

## Checker and compiler limits met (with minimal reproductions)

Profile `makoto-linear/4`, compiler `target/head-d5d61bd/kamotsu`.

1. **Byte decomposition through chained div/mod.** A postcondition
   `be16_of(out@, at) == v` after `out[at] = ((v / 256) % 256) as u8;
   out[at + 1] = (v % 256) as u8` (with `v <= 65535`) is not proved ("no bounded linear
   refutation"). Sequential decomposition proves:
   `let b0 = v / 256; let b1 = v % 256;`, and for 24/32 bits
   `let b0 = v / 65536; let r0 = v % 65536; let b1 = r0 / 256; let b2 = r0 % 256;`.
   Used in `h2_frame::put3` and `put4`.
2. **"sequence read facts".** `write_head` ensuring all nine written octets (length,
   type, flags and four stream octets) exceeds the limit; three facts plus `be24_of` fit.
   Writing the payload before the header (so no preservation facts cross a loop) was also
   needed in `write_data`.
3. **"inequalities per branch" with quantified invariants over struct arrays.**
   `requires forall |i in 0..32| c.swin[i] <= MAXW` on a struct with a `[i64; 32]` field,
   preserved through `c.swin[k] = w + i` in a function with a few branches, is refused.
   The engine therefore keeps per-stream windows unconstrained in `conn_ok` and checks
   each one where it is used (`flow::credit`, `flow::shift` preconditions are met by a
   run-time range test).
4. **"native proof limit: one-layer recursive equations" (K0207) on a large state
   predicate.** With a 50-field `Conn` and `conn_ok(c)` unfolding into `hpack::table_ok`,
   functions that made many field writes and branched (the first `request`, `send_data`,
   `finish`, `dispatch` as one `if`/`else` expression, a loop writing two arrays) failed
   to re-establish `conn_ok`. Splitting them into helpers with one concern each
   (`advance`, `open_slot`, `charge`, `grant`, `decode_pending`, `accept_headers`,
   `start_block`, `extend_block`, `control`) and returning from each branch fixed it.
5. **Parity.** `c.next_id % 2 == 1` in the state predicate, preserved by
   `c.next_id = c.next_id + 2`, needs integer (not rational) reasoning; the engine tests
   the parity at run time in `request` instead, which proves `result.stream % 2 == 1`
   directly.
6. **Large struct literals in example outcomes.** `example goaway(fresh() => Conn { ... }, 0);`
   with the 50-field literal written out fails well-formedness with "unsupported nested
   quantifier"; the same literal behind a `spec fn` (`fresh_closing()`) works.
7. **Unit-returning examples** must be written `example f(...);` and
   `example f(...) forbids ();` (E0772); `== ()` is refused.
8. **E0655**: a `&mut` call cannot be an `if` condition (`if !read_into(&mut b, 5)`);
   bind it with `let` first.
9. **Loop exits.** A `while a && b` loop's exit condition is not available as a fact for
   a postcondition; `hpack::make_room` re-tests after the loop.
10. **0.2 front-end rules met in the first test program:** no string values (`if c { "a" } else
    { "b" }` and `&str` parameters are refused with E0216; use statements and byte
    arrays) and no array longer than 65535 elements (E0403).
11. **Examples are checked against the contract, not the body.** Two `hpack` examples
    stated outcomes the contract admitted but the code does not produce (a field list
    one value short); `test --native` reports such differences as notes. They were
    corrected; every example now states the observed outcome.
12. **Interactive standard output.** `print_str("...\n")` does not flush; only
    `println()` does. A driver talking to another process line by line must end every
    line with `println()`.
13. **Wall time.** All checks on the machine share the witness cache lock
    (`~/.cache/kamotsu/witnesses/v2`); with other lanes running, a library check that
    needs about 2.5 minutes of CPU took 25 minutes of wall time.

## Decisions for the owner

1. **Encoder never indexes.** Requests use static-table references and literals without
   indexing, with a size update to zero in the first block. Simple and stateless; costs
   bytes on repeated metadata (an `authorization` value is sent in full on every call).
   Adding incremental indexing is possible later; say if bandwidth matters.
2. **Memory bounds.** `Conn` is about 22 KB: a 16384-octet header block buffer
   (BLOCK_CAP), the 4096-octet HPACK table, 32 stream slots. Received field lists are
   bounded by `max_list` (at most 16384, advertised as SETTINGS_MAX_HEADER_LIST_SIZE).
   Larger metadata from Kasumi (for example big `grpc-status-details-bin`) would end the
   connection with ENHANCE_YOUR_CALM. Raise the bounds if Kasumi needs it.
3. **Flood limits** are engine constants: 64 CONTINUATION frames per block, 10000
   frames in a row that report nothing, 4 PING replies, 16 SETTINGS ACKs and 8 RST_STREAMs
   queued before `EV_FLUSH` asks the driver to write. Please confirm or give the values
   the Rust middleware used.
4. **Received DATA is released at once** (WINDOW_UPDATE when half a window is used). The
   application cannot slow the server through flow control; the driver must buffer.
   Acceptable for unary gRPC; streaming calls with slow consumers would want an explicit
   release API.
5. **Strict validation of received fields** (uppercase names, connection-specific
   fields, `te` other than `trailers`, values with NUL/CR/LF or surrounding whitespace
   reset the stream with PROTOCOL_ERROR), as RFC 9113 §8.2 requires. Kasumi must comply.
6. **GOAWAY** forgets streams above the last stream identifier without a per-stream
   event; the driver retries them using the identifier in `EV_GOAWAY`.
7. **The test programs are part of the evidence.** `conformance` and `conformance/interop`
   are binary packages depending on the library; they are built, not shipped.

## Manifest grant added by the coordinator (2026-12-18)

`Kamotsu.toml` now grants `alloc`. h2 allocates nothing itself; the grant
is needed because kamotsu links one std for the whole dependency graph and
charges std functions to every package in it. A root depending on h2 and on
prost or kasumi_proto (which import `std::string`) failed with
`error[E0701]: string::string::String::try_clone / try_from / try_push_str
uses alloc, which the package's [capabilities] do not grant`, attributed to
h2. With the grant, h2 alone still checks (2375 obligations) and a 0.2 root
depending on h2 and kasumi_proto and calling both checks (4838 obligations).
The toolchain behaviour is reported to the host-runtime lane.
