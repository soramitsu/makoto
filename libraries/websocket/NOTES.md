# websocket — RFC 6455 for the Niue Pay services (notes)

Lane brief (restated so a successor needs nothing else): RFC 6455 for the
services, both sides. The opening handshake as actix-ws (server) and
tungstenite (client) do it; the frame codec with masking; fragmentation and
incremental UTF-8 validation; ping/pong; close codes and the closing
handshake; the connection state machine; size limits on frames and messages.
Conformance: interop on loopback with what is installed (Node's built-in
WebSocket client; a hand-written peer over raw sockets), plus a corpus of
malformed frames. Write only inside
`libraries/websocket/`. Dependencies from the ready list only: `tokio`,
`http1`, `sha1`, `base64`, `getrandom`. `libraries/tungstenite` is the pinned
Iroha catalog library: read it for style, never edit or depend on it. The
server side is defined over an accepted `tokio` stream plus the parsed
request head, so the `actix_web` lane's 101 hand-off meets it with a thin
adapter.

## Commands (run from `libraries/websocket`; the coordinator re-runs these)

```
export XDG_CACHE_HOME=$PWD/target/xdg-cache
K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu
$K --package . check                                                                  # check
$K --package . test --native --world conformance/world.json > target/test.log 2>&1    # native tests
grep -c differs target/test.log                                                       # must print 2 (see below)
sh conformance/run.sh                                                                 # conformance (builds both binaries)
```

Results on 2026-12-19 after the follow-up, 11:33 to 11:45 JST (frozen
compiler head-d5d61bd; tokio sources as of 11:29:06, the copy that added
`tls_client_handle`, unchanged from the start of the check to the end of the
conformance run):

| what | result |
|------|--------|
| check | exit 0; `proof replay accepted all 8047 obligations`; `check passed: 532 functions, 68 spec functions, 20 lemmas, 495 examples` (the counts include the tokio, http1, sha1, base64 and getrandom closure; 7997 / 531 / 492 on tokio as of 10:08, before `tls_client_handle`) |
| native tests | exit 0; interpreter `522 of 522 tests and examples passed`; native `387 agree with the interpreter, 0 disagree, 135 not run natively` (the 135 are tokio's examples over linear or Shared values, K0506 warnings) |
| `grep -c differs` | `2`: `getrandom::@example5` and `@example7`, the documented exception below; none from this package |
| conformance | `== drivers failed: 0`, exit 0; per driver below |

Without `--world` the native run reports inconclusive examples in tokio's
`deadline` and in `getrandom` (the default world's clock readings and random
bytes run out). `conformance/world.json` supplies 400 clock readings and 256
random bytes, all `0xff` (the value getrandom's own world file uses, so its
`[255]` / `u32::MAX` / `u64::MAX` examples are observed as stated).

### `differs` notes: the documented exception

`test` passes an example whose observed outcome differs from the stated one
when the contract admits both, and prints a note (AGENTS.md, "Found on
2026-12-19"). The only notes left are two from the `getrandom` dependency
(no lane; not edited here):

- `getrandom::@example5`: `random_u32() == Err(-1)`;
  `getrandom::@example7`: `random_u64() == Err(-1)`. Existence examples for a
  host function: getrandom's NOTES says they show that a failure is
  representable at every call site. The world file cannot inject an OS error
  and macOS's `arc4random_buf` never fails, so they can never be observed;
  they are not wrong.
- `@example3` (`fill([0] => [255])`), `@example6` (`Ok(4294967295)`) and
  `@example8` (`Ok(18446744073709551615)`) are written against getrandom's
  world file (`random_hex` all `ff`); with this package's world file, now
  also all `ff`, they are observed as stated. With an all-zero world they
  give notes too (seen at 11:00: five getrandom notes).

The two notes this package had are fixed (see Status, 11:10).

### Conformance programs

From `libraries/`, after `checkout.py` has fetched `sha1`, `base64` and
`getrandom`, with the Makoto tools in `target/toolchain`:

```
sh websocket/conformance/run.sh
```

`BIN` names another tool directory and `NODE` another Node. `SANITIZE=1` adds
the address and undefined behavior sanitizers. `peer/` is built without the
library: it has its own framing, SHA-1 and Base64 and uses only `std`. All
connections are on 127.0.0.1. The script first runs the tests of `peer/` in a
checked build and prints how many examples the compiler omits.

The script runs `server/` and `client/` in two builds, and each result line
names the build:

- "plain build": all 1,462 cases and 10 Node scenarios.
- "contracts checked": every contract is checked while the program runs. The 310
  cases with a message of more than 4,096 bytes are left out here and run only in the
  plain build, because the echo of one frame of 65,535 bytes took 102 seconds (4,092
  bytes: 0.5 seconds). The script prints how many cases it leaves out of each run.

The builds took 9 minutes and the runs 20 minutes on a Mac that was busy with other
builds.

With `SANITIZE=1` the plain builds also leave out the loop invariants and `proof`
blocks of the libraries.

`makoto-package` refuses the `[runtime]` table of a manifest.
`tokio/conformance/build.sh` builds a copy without it, so `workers`,
`task_stack_kib` and `max_handles` have no effect here. The self-hosted runtime
uses one thread for each task and allows 127 open handles.

Mode 4, the server over actix_web, is a program of its own. Its part is
`server/actix.mkt`. The self-hosted compiler refuses it for the reasons at the
top of the file, so it needs the native kamotsu. `actix.sh` prepares the package in a
copy of `libraries`:

```
cp -R . COPY
sh websocket/conformance/actix.sh COPY
kamotsu --package COPY/websocket/conformance/server build
```

`ACTIX=PROGRAM` then adds the runs of mode 4. Without it the script says that
they did not run.

#### Known failures

On the current sources the server cannot open a TLS connection:
`TcpStream::tls_server_no_client_auth` of tokio always returns -EINVAL (see its
NOTES.md). `run.sh` names these runs `KNOWN` and exits 1. Every other failure is new.
With the Python peers and the native kamotsu the same runs fail.

| run | plain build | contracts checked |
|--------|-------|-------|
| `peer SERVER 1 300 0`, `2 100 1`, `3 100 2` and `1 0 3` | all 966 cases pass | the 826 cases that run pass |
| `peer SERVER 4 100 0` and `1 0 3` over TLS | all 258 cases fail | the 233 cases that run fail |
| `peer CLIENT 1 200` | all 238 cases pass | the 93 cases that run pass |
| with `ACTIX`: `peer SERVER 5 100 4` and Node | all 241 cases and 5 scenarios pass (native build) | not run |
| with `ACTIX`: `peer SERVER 6 100 4` over TLS | all 241 cases fail (native build) | not run |
| Node, server modes 0 and 1 | all 10 scenarios pass | not run |

A fix of tokio is prepared but not applied. With it all these cases pass.

#### Cases

`peer/` replaces the Python programs `server_peer.py`, `client_peer.py`,
`wsref.py` and `node_interop.py` of revision 924fb0a69. It has the same case
names, expected lines and seeds. The case `transport/reset-inside-payload` now
comes last in each run. `node_client.mjs` stays because Node's own WebSocket
client is the other implementation in this test.

`peer SERVER 1 300 0` below means seed 1, 300 random cases and server mode 0:

| run | cases | what it covers |
|--------|-------|----------------|
| `peer SERVER 1 300 0` | 453 | an RFC 6455 client written from the RFC against the Makoto server: actix-http handshake rules and refusal responses (RFC 6455 key vector `dGhlIHNhbXBsZSBub25jZQ==` -> `s3pPLMBiTxaQ9kYGzzhZRbK+xOo=`); echo at every length-form boundary (0, 1, 125, 126, 127, 65535, 65536); fragmentation up to 1 MiB in 16 frames; byte-by-byte TCP delivery; pings, unsolicited pongs, a ping between fragments; close echo; the malformed corpus (RSV1/2/3, opcodes 3–7 and 11–15, unmasked client frame, control frames over 125 bytes, unfinished control frame, 1-byte close, ten disallowed close codes, invalid UTF-8 in a close reason, invalid UTF-8 in text: surrogate, overlong, above U+10FFFF, truncated at FIN, split across fragments, fail-fast in the first fragment; continuation without start, data frame inside a fragmented message, non-minimal 16/64-bit lengths, length MSB set, frame over 65536, message over 1 MiB); the transport ending or failing before a frame is complete (end of stream right after the handshake, after one header byte, inside the extended length, inside the mask; RST inside the payload), each answered by `read_event` with the I/O error and `len` 0; 21 UTF-8 boundary sequences split at every byte; 300 random cases (random messages, fragmentation and TCP chunking; random byte strings as text judged by `std::utf8`, which gave the same verdicts as Python's decoder). Every case also checks the server's own line for that connection, and every `error` or `io` line must report `len 0`. |
| `peer SERVER 2 100 1` | 253 | the same with the server echoing in 7-byte fragments (fragment counts checked) |
| `peer SERVER 3 100 2` | 255 | strict RFC 6455 handshake (`strict = true`): versions 7 and 8, short and non-16-byte keys, two keys, HTTP/1.0 and `Upgrade: websocketx` refused |
| `peer SERVER 1 0 3` | 5 | a read deadline passing inside a length field, a mask, a payload, between fragments in the middle of a character, and inside a second fragment; the server sends `tick` at each deadline and must resume the frame where it stopped (the vault's heartbeat pattern) |
| the two kinds of run again over TLS (`SERVER 4 100 0` and `1 0 3`) | 253 + 5 | everything over TLS (wss): `Io::Tls`, test PKI from `libraries/tokio/conformance/make_certs.sh`, the peer trusting the test CA |
| `peer SERVER 5 100 4` and `6 100 4` over TLS, only with `ACTIX` | 241 + 241 | the actix_web front (MODE 4): actix_web (`aw_conn`) reads the request and writes the 101 (with its `date` and `connection: upgrade`); the bytes it holds move to the WebSocket window with `State::take_buffered_into`; the stream becomes `ws_io::Io` with `Upgraded::into_stream` (TCP and, with the PKI, TLS through `aw_conn::open_tls`). Cases: a refused handshake answered with the vault's JSON 400 through actix_web, the 101's fields, six frames sent together with the head echoed in order before a later frame, plus every frame, malformed, transport-end, UTF-8 and random case of mode 0 |
| Node, server mode `0`, `1` and, with `ACTIX`, `4` | 5 + 5 + 5 | Node v26.14.0's built-in `WebSocket` (undici) against the Makoto server: text echo (incl. 65535 bytes and astral characters), binary echo, 300 mixed messages, close with a code and a UTF-8 reason, close without status (Node sees 1005), a frame over the limit (Node sees 1009); mode 1 makes Node reassemble 7-byte fragments; mode 4 goes through the actix_web front. Node offers permessage-deflate; the server ignores the offer and Node reports no extensions. |
| `peer CLIENT 1 200` | 238 | a server written from the RFC against the Makoto client: the request exactly as tungstenite 0.26.2 lays it out (request line, then Host with port, Connection, Upgrade, Sec-WebSocket-Version, Sec-WebSocket-Key; the key is base64 of 16 random bytes; all keys distinct); refusals: status 200, HTTP/1.0, wrong or missing accept, missing or wrong Upgrade, missing Connection, `Connection: keep-alive, Upgrade` (tungstenite compares exactly), unrequested extensions or subprotocol; names and values in any case accepted; a frame in the same packet as the 101; every client frame masked with fresh keys; echo up to 1 MiB; pings; the client's own closing handshake (data frames discarded until the peer's close; and with the peer vanishing); malformed server frames (masked server frame, RSV, opcodes, control length, close payloads incl. 1005, UTF-8, continuation, non-minimal length, frame and message limits); the server ending the stream right after the 101 and inside an extended length (`io -61 ... len 0`); 200 random echo cases; every `error` or `io` line must report `len 0` |

The Python drivers of revision 924fb0a69 were checked to fail when they
should: a wrong expected accept value made 57 of 73 server cases fail; a wrong expected close code failed the
client case.

## Status

2026-12-19 (takeover): inherited 2570 lines in `src/` (ws_utf8, ws_frame,
ws_handshake, ws_proto, and a spec-only ws_io) with no manifest. The previous
agent's scratch copy `target/dev1` showed four open obligations, all in
ws_handshake. Nothing in the inherited files reached the network, installed
anything, deleted files or touched git.

2026-12-19 10:05: with four fixes in ws_handshake (`put` refuses buffers over
2^62 like h1_writer's `put`; `span_ok` tests `k >= len/4` so `4k+4` cannot
overflow; `contains_ci` loops on `e - i >= n` with an early return for an empty
needle; the GET test moved to a helper `is_get` with a direct postcondition,
because the `forall` over a local array stayed open, K0207) `check` passed for
ws_utf8, ws_frame, ws_handshake and ws_proto: 4976 obligations.

2026-12-19 11:00: added `ws_conn` (sans-I/O connection) and `ws_io` (tokio
streams). The inherited ws_io spec was replaced: `Conn`, `conn_ok` and the
`EV_*` events moved to ws_conn; its vault-specific `vault_wait`
(STEP_TIMER/EXPIRED/...) was dropped from the library (see "The vault on this
library": the service loop does this with `read_event` and a deadline);
`server_accept` was added for a head parsed elsewhere. Small contract
additions to the inherited ws_proto (`rx_header` keeps `rx_utf8`, `rx_close`
keeps `max_frame`). Whole package `check` passes (7442 obligations).

2026-12-19 12:30: native tests and the full conformance run pass. The
coordinator re-ran the package at 10:39 (7721 obligations, 1445 loopback
cases, 0 failures) and put it on the ready list.

2026-12-19 11:10 (follow-up from the coordinator): two `differs` notes in
this package's own examples, both fixed so that the examples are decided by
the contracts:

- `ws_handshake::write_request_head` example (stated `out` unchanged on
  `E_WRITE_SPACE`, observed `out[0] == 71`). The code was wrong for what the
  example meant: it wrote through h1_writer's `write_request_line`, which puts
  `GET` before it finds the buffer too short, so a refusal left a partial head
  behind. tungstenite builds the request in a fresh `String`, so there is no
  Rust counterpart to a partial write. Now the target and the values are
  checked as h1_writer checks them and the length is checked before anything
  is written, and the contract states: on any refusal `out` is unchanged; on
  success `out[0..4) == "GET "`, the target is at `out[4..)`, the key at
  `out[target.len() + host.len() + 110..)`. New examples: the full 115-byte
  head for `h`, `/`, `k`; `E_WRITE_TARGET` and `E_WRITE_VALUE` with `out`
  unchanged; a negative example with `H` for `G`.
- `ws_io::read_event` example (Io::Gone, empty window: stated `len 0`,
  observed `len 2`). The example was right and the code was wrong, though
  no frame length was involved: `next_frame` answered `EV_NEED` with
  `len = 2` (the bytes a header needs at least), `fill` failed with `E_GONE`
  and passed `len` through, and `read_event` returned the error with that
  stale `len`. A caller that read `len` after an error would have taken 2 for
  a length. Now every error from `read_event` and `close_handshake` reports
  `len 0` and `code 0` (contract clause `result.event < 0 ==> result.len == 0
  && result.code == 0`), `next_frame`'s errors and `EV_NEED` keep `p`
  unchanged and `code 0` (stated), `fill` passes `len`/`code` through and
  leaves the window unmoved on `Io::Gone` (stated), and `read_event`'s
  contract decides the example: on `Io::Gone` with fewer than two bytes
  buffered the answer is `E_GONE` with `p`, `start`, `end` as they were and
  `len`/`code` 0. `read_event` now runs its first round before the loop
  (helper `round`) so that this clause is proved. Driver cases for what the
  example meant: the transport ending or failing before a frame is complete
  (end of stream after the handshake, after one header byte, inside the
  extended length, inside the mask; RST inside the payload; on the client:
  end of stream after the 101 and inside an extended length); every error
  and io line of both drivers must now show `len 0`.

Also added: MODE 4 of the server binary, the actix_web front (see "Entering
from actix_web"), with its own driver runs over TCP and TLS and a Node run.
After the follow-up: `grep -c differs` prints 2 (getrandom, the documented
exception) and the full run passes (tables above).

## Public API

Modules (all prefixed `ws_`, globally unique):

- `ws_utf8`: incremental UTF-8 DFA (`next_state`, `scan`, `valid`); spec
  `transition`/`run` with lemmas `run_step`, `run_empty`, `run_split`,
  `run_reject`.
- `ws_frame`: opcodes, `parse_header(data, server, max_frame) -> Head`,
  `write_header`, `mask_copy` (with the round-trip lemma), close payloads
  (`parse_close` with the actix and tungstenite code sets, `write_close`,
  `char_boundary_prefix`).
- `ws_handshake`: server `check_request` (actix-http order and rules;
  `strict` = RFC 6455), `accept_key`, `write_accept` (129 bytes),
  `write_refusal` (actix's statuses and reasons); client `new_key`,
  `write_request_head`, `finish_head`, `check_response` (tungstenite rules,
  plus refusing unrequested extensions).
- `ws_proto`: the state machine as a Copy value `Proto` (`OPEN`,
  `CLOSE_SENT`, `CLOSE_RECEIVED`, `CLOSED`), `rx_header`, `rx_payload`,
  `rx_close`, `tx_frame`, `error_code` (1009 / 1007 / 1002).
- `ws_conn` (sans-I/O): `Conn { p, start, end, event, len, code }` over the
  caller's buffers `inb` (bytes received, live window `start..end`), `msg`
  (the message being assembled), `ctl` (control payload, 125 bytes), `wbuf`
  (the frame to write). `open(server, max_message, max_frame, pending)`,
  `next_frame` (one frame: `EV_NEED` with the bytes needed, `EV_FRAGMENT`,
  `EV_TEXT`/`EV_BINARY` with the whole message in `msg[0..len)`,
  `EV_CLOSE`/`EV_PING`/`EV_PONG` with the payload in `ctl[0..len)`, or a
  negative error), `compact`, `encode` (masking key supplied by the caller;
  zero for a server), `encode_close` (reason cut to 123 bytes at a character
  boundary, as actix-ws does).
- `ws_io` (tokio): `Io { Tcp, Tls, Gone }`, `io_read`, `io_write`,
  `io_close`, `fill`, `send_frame`, `send_close` (client masking keys from the
  OS, one per frame), `read_event` (loops over frames, answers pings, echoes
  the peer's close, returns the next message or control event),
  `close_handshake`, `server_accept`, `server_handshake`, `client_handshake`.
  Errors: `E_TIMEOUT -60`, `E_EOF -61`, `E_IO -62`, `E_GONE -63`,
  `E_BUFFER -64`, `E_HEAD -65`, `E_STALL -66`. A timeout leaves the
  connection resumable (`conn_ok` holds on every result, proved; resuming was
  run by the MODE 3 cases).

## What is proved

Every public function has a contract and at least one proved positive and
one proved negative example (41 functions, counted from the native test log),
and no example of this package prints a `differs` note.
Beyond memory and arithmetic safety and termination (the read loops carry a
2^32-round fuel and return `E_STALL`):

- UTF-8: the incremental scan equals the spec DFA run over any split
  (`run_split`); `next_frame` returns `EV_TEXT` only when the DFA run over the
  final frame's bytes, from the state carried over from earlier fragments,
  ends in ACCEPT.
- Masking round-trips (`mask_round_trip`); written headers satisfy
  `header_ok` and have the stated length.
- Every frame written goes through `tx_frame`: nothing is sent after our
  close, control frames are never fragmented or over 125 bytes, fragments keep
  their type, server frames are unmasked. `encode_close` only writes codes in
  the actix set.
- Receive: control frames over 125 bytes or unfinished, RSV bits, unknown
  opcodes, the wrong masking direction, non-minimal lengths, frames over
  `max_frame`, messages over `max_message` and invalid close payloads are
  refused; a valid close moves `OPEN -> CLOSE_RECEIVED` and `CLOSE_SENT ->
  CLOSED`; `EV_CLOSE` from `read_event` means `CLOSED` (our echo was sent).
- Handshake: `HS_OK` implies a GET request line; strict mode implies a
  24-byte key; `C_OK` implies status 101 and HTTP/1.1 or later.
  `write_request_head` leaves `out` unchanged on any refusal and on success
  starts with `GET `, followed by the target, with the key at its stated
  place.
- Errors carry no length: every error from `next_frame`, `read_event` and
  `close_handshake` has `len 0` and `code 0`; a gone transport with no header
  buffered gives `E_GONE` and the connection unchanged.

Not proved (checked by conformance instead): that `accept_key` computes
base64(SHA-1(key ++ GUID)) (known answers in examples and the RFC vector in
the drivers); byte order and delivery of the tokio streams (tokio's contract).

## Differences from the Rust crates (decisions for the owner)

The defaults follow actix-http 3.18.12 / actix-ws 0.4.0 on the server and
tungstenite 0.26.2 on the client, except where noted. Each difference is
stricter than Rust; none changes what a well-behaved peer sees:

1. Non-minimal length encodings are refused (1002). actix and tungstenite
   accept them; RFC 6455 §5.2 says the minimal encoding MUST be used.
2. A close frame over 125 bytes is refused (1002). actix turns it into a
   close without status.
3. Fragmented text is validated incrementally and fails fast. actix-ws
   validates single text frames but passes continuation frames on raw.
4. A Sec-WebSocket-Key value over 4096 bytes is refused (actix takes any
   length). `strict = true` additionally requires HTTP/1.1, token lists, a
   single version 13, and a single 24-character key decoding to 16 bytes.
5. `write_accept` omits the `date` header actix adds to the 101.
6. The client refuses a 101 carrying `Sec-WebSocket-Extensions` (it offered
   none; tungstenite does not check). Like tungstenite it compares the first
   Connection value with `Upgrade` exactly, so `keep-alive, Upgrade` is
   refused.
7. On a protocol error the conformance binaries send `error_code`'s 1002,
   1007 or 1009. The vault itself always sends 1002 "protocol error" (see
   below); that choice belongs to the service, not the library.
8. Close codes accepted on receive: the server uses actix's set
   (1000–1003, 1007–1014, 3000–4999), the client tungstenite's; both are in
   `ws_frame::code_allowed`.
9. Limits: actix's default 65,536 bytes per frame is the caller's
   `max_frame`; actix-ws has no separate message limit, ws_conn requires one
   (`max_message`, at most `msg.len()`). Suggested for the vault: 65,536 for
   both (its clients only send pings and closes).

## Who uses WebSocket in the Rust services

- `niue-fi-core/kyc-vault` (actix-ws 0.4.0 over actix-http 3.18.12): the only
  WebSocket endpoint, the KYC status stream (`handlers.rs:1310-1479`). Server
  side only. A failed `actix_ws::handle` becomes the vault's own JSON 400
  `WEBSOCKET_UPGRADE_REQUIRED` (not actix's HandshakeError response), so the
  service lane writes that body; `check_request` gives the refusal code.
  The loop answers pings with pongs, echoes a close, closes 1002 "protocol
  error" on any protocol error, closes 1008 "access token expired" at expiry,
  1011 on serialization/read failures, and sends a text heartbeat plus a ping
  `kyc-status` every 30 s; it polls every 2 s.
- `niue-core` and `niue-fi-core/backend` declare `tokio-tungstenite 0.26`
  in Cargo.toml, but no Rust source in either uses it (searched for
  `tungstenite`, `connect_async`, `WebSocketStream`, `ws://`). tungstenite
  0.30 reaches niue-core only through the `iroha` crate (the catalog
  `libraries/tungstenite` lane). The client side here follows tungstenite
  0.26.2 for completeness and for a later replacement of Iroha event streams.
- `services/kyc_vault/src/main.mkt` has the one `pending_tungstenite`
  placeholder (definition line 97, used once at line 305). It is misnamed: the
  vault uses actix-ws. Replace it with this library when the vault reaches
  phase two (this lane did not edit the service).

## Entering from actix_web (the 101 hand-off)

actix_web (`libraries/actix_web`, NOTES "The 101 hand-off") writes the 101
itself, so the vault does **not** call `ws_io::server_handshake` (that one is
for a raw accepted stream: it reads and judges the head and writes its own
101, without actix's `date`). The path, as MODE 4 of
`conformance/server/src/main.mkt` runs it (`actix_session`):

1. `conn.next(&mut st, &cfg)` returns the request; `req.data.head` is the
   head as received and `req.data.fields` uses h1_request's layout (4 offsets
   per field), so the head array for `check_request` is
   `[method_s, method_e, target_s, target_e, minor, count]` from `req.data`.
2. `ws_handshake::check_request(&req.data.head, &head, &req.data.fields,
   req.data.count, false, &mut key)`. Not `HS_OK`: answer with the vault's
   JSON 400 through `conn.respond` (body is the service lane's; the binary
   writes `{"code":"WEBSOCKET_UPGRADE_REQUIRED","message":"websocket upgrade
   required"}`) and `conn.close`.
3. `accept_key(&req.data.head, key[0], key[1], &mut acc)` (28 bytes);
   `aw_response::new(101)` with `upgrade: websocket` and
   `sec-websocket-accept`; `conn.upgrade(&mut st, req, resp, &cfg)` writes the
   101 (actix_web adds `connection: upgrade` and `date`, no content-length).
4. Bytes already buffered: every byte the peer sent after the upgrade request
   head (a first frame, or anything pipelined) is in `st`, and nothing past
   them has been read from the stream. `st.take_buffered_into(&mut inb)` moves
   them to `inb[0..n)` without allocating; check `n == st.buffered()` taken
   before the call (0 with nothing moved means `inb` was too short: refuse).
5. The stream: `u.into_stream()` gives `Ok(Ok(tcp))` -> `Io::Tcp`,
   `Ok(Err(tls))` -> `Io::Tls`, `Err(UP_CLOSED)` -> `Io::Gone` (helper
   `to_io`). Over TLS, records the TLS layer decrypted ahead stay inside the
   `TlsStream` and come out of `ws_io`'s next read, so nothing is lost.
6. `ws_conn::open(true, max_message, max_frame, n)` and the `read_event`
   loop below; `io_close(io)` at the end.

The MODE 4 drivers check that frames sent in the same packet as the head come
out first and in order, over TCP and over TLS (`aw_conn::open_tls`), and Node's
client goes through the same path.

## The vault on this library (for the kyc_vault lane)

```
// steps 1-6 above give io, inb[0..n) and
let c: Conn = ws_conn::open(true, 65536, 65536, n);
loop:
  deadline = min(next poll (2 s), next heartbeat (30 s), token expiry)
  e = ws_io::read_event(&io, c, inb, msg, ctl, wbuf, deadline)
  e.event == E_TIMEOUT -> poll / send_frame(OP_TEXT heartbeat) + send_frame(OP_PING, b"kyc-status")
                          / at expiry send_close(1008, b"access token expired"); resume with e
  e.event == EV_PING / EV_PONG / EV_TEXT / EV_BINARY -> continue with e (the pong is already sent)
  e.event == EV_CLOSE -> done (echo already sent; state CLOSED)
  e.event in -34..=-1 -> send_close(1002, b"protocol error"); done
  any other negative -> transport gone; done
```

## Requests to other lanes

- `kyc_vault`: replace `pending_tungstenite` with this library (server side;
  rename the placeholder), entering as in "Entering from actix_web".
- `getrandom` (no lane): nothing required; its `Err(-1)` existence examples
  print `differs` notes in every package that tests through it (see the
  documented exception above).

## Checker and compiler limits hit (frozen compiler head-d5d61bd)

- ICE: a `loop` whose only exits are `return` statements, as the last
  statement of a function, is refused with `E0890 internal compiler error: the
  front end produced ill-formed Core (E0907) ... a path through the body
  completes without Return or Unreachable`. Reproduced with this whole
  program (plus a `main` calling it), both as below and with a unit return and
  `return;`:
  ```
  partial fn spin(x: u64) -> u64 {
      let mut n: u64 = x;
      loop {
          if n == 0 {
              return n;
          }
          n = n - 1;
      }
  }
  ```
  Workaround: `while <bound> { ... }` followed by a final expression.
- `print_str` takes only a string literal (E0504): pass a tag and branch.
- A dependency's `#[test]`s count against the root's capabilities: tokio's
  tests print, so this library needs `io = true` though it never prints (E0701).
- A spec file whose module is not in `[library] modules` stops the front end
  (K0003), so a spec cannot sit in `src/` ahead of its implementation.
- K0207 branch budget: `send_close`'s postcondition needed `encode_close`
  to state `result.event != 0` directly; deriving it from the other clauses
  ran out of branches.
- K0207 on a `forall` over a local array in `check_request` (the GET test):
  replaced by a helper with a direct postcondition (`is_get`).
- K0207 (number of branches, then inequalities per branch) on
  `write_request_head`'s byte pins while the writes sat in the function with
  the validation: proved after moving the writes into `head_bytes` with a
  `requires` for the size, writing the pinned bytes last through small
  helpers (`put_key`, `put_front`) whose frame conditions are ranges, and
  stating the key position as `target.len() + host.len() + 110` instead of
  `result - 2 - key.len()`.
- A clause about `Io::Gone` is written as `match io { Io::Gone => ..., Io::Tcp(_)
  => true, Io::Tls(_) => true }` in `ensures` and loop invariants; that proves.
  To make it hold through `read_event`'s loop, the first round runs before the
  loop and the loop invariant carries the negated premise.
- Negative examples are proved from the contract alone, so each one forced a
  contract clause (`next_frame`'s UTF-8 run for `EV_TEXT`, `encode_close`'s
  code set).

## Not done / not verified

- No run against the Rust crates themselves (no cargo, by rule): the actix
  and tungstenite behaviour is taken from reading their registry sources
  (actix-http 3.18.12, actix-ws 0.4.0, tungstenite 0.26.2) and written into
  the peer's expectations.
- The client was run only against the hand-written peer (Node has no built-in
  WebSocket server).
- The client over TLS (`connect_tls` + `client_handshake`) was not run; the
  server over TLS was. The `Io::Tls` arms are the same code as the TCP arms.
- The conformance server serves connections one after the other. ws_io keeps
  no shared state (each connection has its own buffers), but concurrent
  connections were not run.
- permessage-deflate and subprotocols are not implemented (actix-ws 0.4 has
  neither; the vault uses neither).
- The stale-`len` defect was found by the example note and reasoning, not by
  a driver run against the old code (the old binaries were rebuilt); the new
  transport-end cases would have shown `len 2` (or the header length) there.
- The conformance run of 11:33 had one failure, `malformed/frame-over-limit`
  over wss (`BrokenPipeError`): the driver sent the whole 65,537-byte frame
  while the server, which refuses on the header, had already closed. A
  harness race, not a server fault (the server's line was right); both
  drivers now send only the header and a few payload bytes for that case, and
  `malformed` tolerates a broken pipe while sending. The 11:42 run (table
  above) passed. The client over TLS (`tls_client_handle` / `connect_tls`) is
  still not run here.
