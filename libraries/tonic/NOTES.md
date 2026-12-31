# tonic: unary gRPC client for Makoto 0.2 (notes)

Lane: `tonic` + `kasumi_client` (taken over 2026-12-19 from an agent cut off on
2026-12-18 at about 23:15). Brief: unary gRPC over `h2` on `tokio` TLS with ALPN
`h2`, grpc-status and trailers (including trailers-only responses), deadlines
through `grpc-timeout` and a local deadline, reconnect after GOAWAY or a dropped
connection, message size limits. Conformance against a Node `http2` gRPC test
server on loopback; a 100,000-call run recording RSS and descriptors.

## Renames and signature changes

Second landing, staged 2026-12-19 to 2026-12-23, landed together with kasumi_client:

| change | effect on a caller | what to do |
| --- | --- | --- |
| `tn_call::Outcome` has a new public field `framing: u8` (the `tn_body::FEED_*` refusal that ended the call, else 0) | code that writes an `Outcome` literal; none of the consumers does (core_fees, fi_cases, fi_registration, operator_gateway, fi_store, fi_bank searched) | add `framing: 0` |
| a call that finds every pool slot taken **waits** for room until its deadline, then DEADLINE_EXCEEDED (kind TIMEOUT, `sent == false`, `fresh == false`); with `deadline::NEVER` it waits until a slot frees or the pool closes. Was RESOURCE_EXHAUSTED at once | a caller that matched on RESOURCE_EXHAUSTED for a full pool | match on DEADLINE_EXCEEDED with `sent == false` |
| `tn_status::percent_decode` writes nothing when it refuses (`None`): `out` is unchanged | the one caller (`tn_pool`, grpc-message) never read `out` after `None` | nothing |
| `tn_body::feed`: contract states the five prefix octets in `head` for a fresh assembly and that a compressed flag changes nothing else | none | |
| worker key copies are wiped (`os_wipe`) when a worker forgets its target | none | |
| `h2`'s module `frame` is `h2_frame` (h2's owner, already live; `flow`, `huffman`, `hpack`, `conn` keep their names) | a program can link tonic with `norito` and the Iroha libraries (before: K0003) | nothing |

## Examples decided by the environment

`tn_call::@example3` (`new_link() admits None`): `new_link` allocates its buffers, so
`None` (memory exhausted) and `Some` are both outcomes the contract admits; which one an
evaluation observes is decided by the environment, not the code. The test log's
`differs` note for it ("Stated None, observed Some") is expected and stays.
`tn_body::@example4` and `tn_status::@example20`, the other two `differs` notes of the
first round, were decided in the contracts: `feed` now states the prefix octets (the
example's `head[4]` is 1, as observed), and `percent_decode` writes nothing on a
refusal (decision above; the example states `out` unchanged).

## For the compiler lane

1. **`check` accepts an unbounded `forall` in an `ensures` that the interpreter then
   refuses.** `target/repro/forall_ensures` (frozen compiler head-d5d61bd):

   ```
   pub fn zero() -> u64
       ensures result == 0
       ensures forall |m: u64| result <= m;
   example zero() == 0;
   example zero() != 1;
   ```

   `check`: passed, 6 obligations (`check.log`). `test`: `rf::@example1 ... FAILED`,
   K0504, `Unknown("unbounded quantifier over \`m\`")` (`test.log`, exit 1). Either
   `check` should refuse the clause or the interpreter should evaluate it (u64 is
   finite; the clause follows from `result == 0`). Found in `tn_body::fresh`, whose
   clause was removed.
2. **Internal compiler error on matching an enum with a linear payload (probe3):
   not reproduced.** The original `target/probe3` hit `U0002: Ukehi cannot encode this
   Core: a variant projection not followed by a payload field` at
   `Wire::Open(s, e) => run(&s, &mut e, d)` (an enum holding a `socket::TlsStream` and
   an h2 connection); its source was later overwritten, only `check.log` remains. Four
   reconstructions on head-d5d61bd do not reproduce it: `target/repro/enum_linear` and
   `enum_tls` (payload bound `mut e`) pass `check`; `enum_linear_nomut` and
   `enum_tls_nomut` (`e` without `mut`, as in the log) are refused correctly with
   E0653 (`e` is not declared `let mut`). Not worked around anywhere: tonic keeps the
   linear stream in task locals for the reasons in `tn_pool.spec.mkt`.
3. (withdrawn: kasumi_client's file reads do not need `os_file_stat`; `os_open` mode 4 of
   head-d5d61bd makes the owner-only check. See its NOTES, "The file checks".)
4. **`mk_s128` (C0712)**: kasumi_client's test program reached Core type 128 on a
   struct after kc_snapshot and kc_profile joined it; worked around with the padding
   package `kasumi_client/layout/aa_kc_pad` (AGENTS.md case 1b).

## Commands of the runs below (from `libraries/tonic`)

These are the commands of 2026-12-23. The conformance run now builds with the
self-hosted tools, see "Conformance".

```
K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu
export XDG_CACHE_HOME=$PWD/target/xdg-cache

# check
$K --package . check
# native tests (the tokio clock examples need the world file)
$K --package . test --native --world conformance/world.json
```

## State (2026-12-23, night)

Landed over the live library together with `kasumi_client`; see that library's NOTES.

## Status (second landing)

Frozen compiler, on the staged copy (logs in `../kasumi_client/target/lane/logs`): check 5,984
obligations, 568 functions, 368 examples (`c-tn-check`); 385 of 385 in the interpreter, 267
agree natively, 0 disagree, 118 not run (`c-tn-test`); conformance with `--leak 100000` 120
passed, 0 failed (`c-tn-leak`). In place after the landing: not run yet (landed 2026-12-23 23:23:51 JST; the files are the staged ones byte for byte).

## Design

- `tn_pool::start(t, workers, queue)` validates the target (`tn_call::target_ok`:
  non-empty trust list, host, server name, authority; certificate and key both or
  neither; pins a multiple of 32 octets; connect time > 0) and spawns `workers`
  tasks. Each owns one connection, opened lazily, and carries one call at a time.
  `call` puts the work on a FIFO board; when every slot is taken the caller waits for
  room until its deadline, in a line kept in arrival order as in the Rust channel's
  tower `Buffer` of 64: a freed slot wakes the first (`task_unpark`), and a caller that
  just finished a call cannot overtake (`reserve`, `leave_line`). A deadline that passes
  while waiting or queued is DEADLINE_EXCEEDED with `sent == false, fresh == false`.
  (Until 2026-12-23 the staged copy polled every 2 ms without an order. Under load the
  finishing caller took the freed slot again and again and others ran out their 5 s: of
  15 rounds of 8 to 400 calls on one connection 7 had a failed call, while a 5 ms ticker
  beside them was never more than 62 ms late. With the line, 40 rounds and no failed
  call, on the same loaded Mac. `cases/` keeps the shape that failed most.)
- A call on an idle connection first polls it without blocking, so a GOAWAY or a
  close that already arrived makes the worker reconnect before writing. A call is
  never sent twice: a GOAWAY that refuses our stream, or RST_STREAM REFUSED_STREAM,
  is reported with `refused == true` for the caller to decide.
- A timed-out read cancels the stream (RST_STREAM CANCEL) and keeps the
  connection (the runtime's TLS read timeout leaves the stream usable); failed
  writes, EOF, connection errors and GOAWAY close it.
- Outcome fields: `kind` (OK, STATUS, PROTOCOL, TRANSPORT, TIMEOUT, LOCAL), `code`
  (the code tonic 0.14.8 reports), `sent`, `refused`, `fresh` (this call opened
  the connection), `h2`, `net`, `http`.

Behaviour matched to tonic 0.14.8 / hyper 1.12 (sources in the cargo registry):
200 without grpc-status is Unknown; HTTP fallback 400 Internal, 401
Unauthenticated, 403 PermissionDenied, 404 Unimplemented, 429/502/503/504
Unavailable, else Unknown; h2 reset codes through `code_from_h2`; RST_STREAM
NO_ERROR or CANCEL after the response headers is a clean end of body (Unknown,
or Internal when part of a message was buffered); END_STREAM without trailers is
Unknown, or Internal ("Unexpected EOF decoding stream.") with octets of an
unfinished message; compressed flag without grpc-encoding Internal; grpc-encoding
other than identity Unimplemented; length above the limit OutOfRange (checked on
the announced length); grpc-message percent-decoded, non-UTF-8 gives Unknown.

Deliberate differences (owner may want to review):
1. A second response message is refused (Internal); tonic decodes and drops it.
2. Undecodable `grpc-status-details-bin` is Internal; tonic panics.
3. A local deadline is DEADLINE_EXCEEDED (kind TIMEOUT); tonic reports Cancelled.
4. N connections with one stream each instead of multiplexed channels.
5. The response header list is limited to 16 KiB (hyper's default; the Rust Kasumi
   client allows 64 KiB of metadata).
6. Not available from the host runtime: TCP_NODELAY (the Rust transport sets it).
   Key material copied into each worker's `Target` is wiped with `os_wipe` when the
   worker forgets it.
8. For h2: response header lists are capped at 16 KiB with no setting; the Rust
   Kasumi client allows 64 KiB. The request to h2's owner is in kasumi_client's
   NOTES ("For h2").

## Conformance (`conformance/`)

`server.js` (Node 26 `http2`, frames written by hand, TLS 1.3 with client
certificates, plus an ALPN-http/1.1 TLS port and a stalling TCP port),
`client/` (a program that drives `tn_pool` from standard input), `cases/` (the
commands for the client and the answers they must give, written with the
standard library alone), `make_certs.sh` (throwaway P-256 PKI), `run.sh`.

```sh
BIN=target/toolchain sh libraries/tonic/conformance/run.sh
BIN=target/toolchain sh libraries/tonic/conformance/run.sh --leak 100000
```

The first command has 112 checks and the second 120. The script needs `node`
and `openssl` and listens only on 127.0.0.1. `CHECKED=1` checks contracts while
the client runs, `SANITIZE=1` adds the address and undefined behavior
sanitizers, and `PROGRAMS` names a directory with earlier builds of `client` and
`cases`.

The self-hosted compiler checks loop invariants in every build. The one in
`sha2::update` recurses once for each octet, so a task that hashes a server
certificate for the pin check runs out of stack at some size. On macOS a
certificate of 399 octets works and one of 618 ends the plain build with SIGBUS.
The test certificate has 399. `SANITIZE=1` leaves loop invariants and proof
blocks out, because its stack frames are larger. A native build has no such
limit.

`server.js` stays in JavaScript: Node's `http2` is an implementation
that shares no code with Makoto.

Cases (all pass in `target/conf3.log`): echo 0 B to 4 MiB both ways (flow
control, 1-octet DATA frames), request metadata (te, content-type, `Bearer`
token, authority, grpc-timeout only with a deadline and `timed`), trailers-only
grpc-status 1..16 and 0, status after a message, grpc-message UTF-8 / not UTF-8
/ truncated / bad percent, details decoded / not base64, missing grpc-status,
grpc-status abc / 17 / 00, no trailers, HEADERS-only 200, HTTP 400..504 without
grpc-status, compressed flag, flag 2, gzip encoding, two messages, partial
message, status 0 without a message, response over / at the limit, announced
2^31-1, request over max_send, slow within the deadline, slow past it, stalls
before and after headers (server sees RST_STREAM CANCEL, connection kept),
RST_STREAM 7/2/8/11/0 before headers, NO_ERROR mid-message, INTERNAL after
headers, END_STREAM empty / after prefix / mid-prefix / mid-message, GOAWAY then
reconnect, GOAWAY below our stream (refused), drop before and mid response,
session destroy, connection refused, untrusted server, name mismatch, IP SAN,
pin mismatch, no pins, empty trust list refused at start, certificate without key
refused, server requiring a client certificate, no ALPN h2, handshake stall with
call deadline (~1 s) and with the 5 s connect timeout, full pool, deadline while
queued, full pool waits for room (8 calls of 300 ms on 4 workers, all ok), the wait
ends at the deadline (1 ok, 3 DEADLINE_EXCEEDED at about 500 ms), full pool without a
deadline waits until room, no caller of a full pool is starved (200 calls of 5 ms from 8
tasks on one connection with a 5 s deadline, all ok; fails without the line), 2000 calls on 16 tasks over 4 connections.

Leak run (`target/conf3.log`): 100,000 echo calls of 256 B on 32 tasks over 8
connections, all ok in 28.4 s; driver RSS 11,184-11,424 KiB from 20 % to the end
(10,912 at the end), 15 descriptors throughout, no reconnects; then 20,000
calls with a GOAWAY after every 50th stream of a connection: 391 reconnects,
252 calls refused by a GOAWAY that crossed the request (all `refused`, none
lost or corrupted), descriptors 15 after, server sees 8 live sessions.

## Inherited files reviewed (2026-12-19)

`src/tn_status`, `tn_meta`, `tn_body` (unchanged except the `fresh` ensures),
`tn_call`, `tn_pool` (rewritten), `target/run_check.sh`, `target/probe1-4`
(throwaway packages; probe3 hit an internal error matching an enum with a linear
payload), `target/pool_extra.mkt` (draft, now merged), `target/check.log` (the old
check with 10 open obligations). Nothing reaches beyond loopback, installs
anything, deletes outside the package or touches git.
