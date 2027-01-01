# tokio — the runtime layer for the Makoto port (notes)

**Behaviour change for dependants (2026-12-19, review fixes; signatures unchanged):**
- `TcpStream::tls_client(.., roots, ..)` and `connect_tls(.., roots, ..)`:
  empty `roots` used to mean "OpenSSL's default store" (which `SSL_CERT_FILE` /
  `SSL_CERT_DIR` control). It is now refused with `INVALID` / -EINVAL before
  any TLS host call (`connect_tls` refuses before connecting). To trust
  public CAs, read a bundle file and pass its bytes.
- `TcpStream::tls_server(client_roots, ..)`: empty `client_roots` used to turn
  client-certificate verification off. It is now refused with `INVALID` /
  -EINVAL. New, additive: `TcpStream::tls_server_no_client_auth(cert_chain,
  key, alpn, deadline_ms)` for a server that authenticates no client
  (callers that passed `&[]` on purpose, e.g. `actix_web::aw_conn::open_tls`
  callers, switch to it).
- See "Review findings" below for F2 (strict DNS name checks after the
  handshake).

**New, additive: `socket::tls_client_handle` (copied into `src/` at
2026-12-19 11:29:06 JST).** The raw-handle form of `TcpStream::tls_client`,
for callers that keep raw handles (reqwest's keep-alive pool): signature,
contract and checks in "tls_client_handle" under "Review findings".
`tls_client` is now a thin wrapper over it, with unchanged behaviour (the same
46-case TLS matrix, `tls_review` and names corpus pass). `tls_names::host_kind`
gained one ensures clause (`result != HOST_INVALID ==> 1 <= host.len() <=
253`), a strengthening only. Every dependant's check log from before
11:29:06 JST predates this copy.

Status (2026-12-19, after the review fixes): all nine modules check with
nothing open; the native conformance binaries (sync stress, 64-client echo,
TLS matrix with the F1/F2 cases, tls_names differential corpus) pass. The
2026-12-18 runs below are kept; the 2026-12-19 runs are in "Review findings". This
file is kept current by the lane that owns `libraries/tokio/`. The
"Conformance" section records the exact commands run and what they printed.

## What the library is

A Makoto 0.2 library (`[library]`, strict `[verification]`, proof profile
`makoto-linear/4`) that replaces the parts of tokio the Niue Pay middleware
uses. Modules (flat module namespace, so none is called `net`, `time`,
`sync` or `task`, which `std` or the drafts already use):

| module      | replaces                                  | main types / functions |
|-------------|-------------------------------------------|------------------------|
| `deadline`  | `tokio::time` (Instant, timeout_at, sleep) | `Clock` (monotone: max of successive `os_steady_ms` reads), `after`, `earliest`, `expired`, `remaining`, `connect_timeout`, `jittered`, `pause_before`, `sleep_until` |
| `socket`    | `tokio::net`, `tokio-rustls`/`openssl`     | linear `TcpListener`, `TcpStream`, `TlsStream`; `listen`, `connect`, `connect_tls`, `accept`, `read`, `read_exact`, `write_all`, `shutdown_write`, `tls_client` (roots, optional client cert+key, ALPN list, optional "ALPN required"), `tls_client_handle` (the same on a raw handle, returns the handle), `tls_server` (required client certificates, ALPN), `tls_server_no_client_auth`, `alpn`, `peer_certificate`, `close`; `NetError { kind, status }` |
| `tls_names` | rustls-webpki name rules                  | `host_kind` (IPv4 / IPv6 / DNS / invalid), `dns_id_matches` (webpki presented-vs-reference match), `leaf_dns_verdict` (DER walk to the leaf's subject alternative names); constants `HOST_*`, `NAME_OK`, `E_*` |
| `wait`      | (shared)                                  | `WaitError { kind, status }`, `Waiters` (FIFO of parked tasks), `gave_up`, `fail` |
| `semaphore` | `tokio::sync::Semaphore`                  | `Semaphore` (clonable handle), linear `Permit`; `new`, `acquire(n, deadline)`, `try_acquire`, `available`, `waiting`, `close`, `Permit::units`, `Permit::release` |
| `mpsc`      | `tokio::sync::mpsc` (bounded)             | linear `Receiver`, linear `Sender`; `channel(cap)`, `sender`, `clone`, `send(msg, deadline)`, `try_send`, `recv(deadline)`, `try_recv`, `queued`, `close`; `SendError { kind, status, msg }` hands the message back |
| `oneshot`   | `tokio::sync::oneshot`                    | linear `OneReceiver`, linear `OneSender`; `oneshot(max_len)`, `sender`, `send`, `wait(deadline)`, `try_take`, `close` |
| `flight`    | `FreshFlight` (staging_native_fees.rs)    | `Flight`, linear `Turn`, `Outcome`; `flight(max_len)`, `join(deadline)`, `Turn::leads`, `seal`, `finish`, `outcome` |
| `joinset`   | `tokio::task::JoinSet` (bounded)          | `JoinSet`, linear `Slot`; `join_set(limit)`, `admit(deadline)`, `spawn_failed(id)`, `running`, `lost`, `join_all(deadline)`, `close`, `Slot::id`, `Slot::finish(value)` |

All payload-carrying types are monomorphic: messages, one-shot values and
flight results are `Vec<u8>`; join-set results are `u64`. Kotowari 0.2 has
no generic closures (E0207), so a lock body cannot move a value of a type
parameter it does not know; callers encode their values as bytes.

Deadlines are absolute `os_steady_ms` milliseconds; `deadline::NEVER`
(`u64::MAX`) means none. `DEADLINE`/`MUTATION_DEADLINE` of
`niue-core/src/kasumi_state.rs` (5 s / 20 s) become
`clock.after(5000)` / `clock.after(20000)`, its jittered capacity pauses
become `jittered(base, random)` + `pause_before(now, pause, deadline)`.

## Consumers must know

- **Effects.** A package depending on `tokio` must grant `alloc`, `net`,
  `time` and `thread` in `[capabilities]` even if it calls none of the
  functions that use them: the front end checks every function of a
  dependency (E0701). Binaries also need a `[runtime]` table.
- **One blocking operation per handle.** The host allows one blocking call
  per socket at a time (a second gets `-EBUSY`); a stream cannot be read in
  one task and written in another. Linear handles make sharing impossible
  without `Shared`, which the library never does.
- **Deadlines are per call.** Pass the same deadline to every call of an
  exchange to bound the exchange. Name resolution inside `connect` is not
  bounded by the deadline (host runtime: resolution runs on the blocking pool).
- **TLS keys.** The library takes PEM keys as slices and does not copy or
  zeroise them; the caller owns those buffers.
- **TLS 1.3 client certificates.** A server that rejects the client's
  certificate does so after the client's handshake completed; the client
  sees the failure at its first `read` (host runtime behaviour, TLS 1.3).
- **Spawning workers with a join set.** Move the linear `Slot` (and any
  linear stream) into the `task::spawn` closure and `task_detach` the handle.
  When `task::spawn` fails, the front end drops the closure and the linear
  values captured in it (see "language findings"): call
  `set.spawn_failed(slot_id)` with the id read before spawning.
- **Stray wakes.** The wake for a granted waiter is sent after unlocking, so
  a waiter that gave up at its deadline can receive it later. A task that
  also calls `task_park` itself must tolerate a spurious return (every wait
  loop in this library re-checks its state).

## What is proved (by `kamotsu check`, nothing open)

Every public function has a contract in `src/<module>.spec.mkt` with at least
one proved positive and one proved negative example. Highlights:

- `socket`: `read` returns `n <= out.len()`; `read_exact` succeeds only with
  `n == out.len()` (the loop invariant `filled <= len` and the exit test give
  "every byte of the window"); `write_all` succeeds only with
  `n == bytes.len()`; every error has `1 <= kind <= 5` and a host status in
  `-4095..=0`, and the kinds that cannot occur are excluded per function
  (`read` never reports `EOF` as an error: 0 is end of stream). Every early
  return consumes its linear handle (the linear checker refuses otherwise);
  `close` of a forged handle (`<= 0`) returns `-EBADF` without a host call.
  `alpn_list_ok` proves the wire-format facts the host relies on.
- `deadline`: `Clock::observe`/`now` are monotone (`result >= old.last`,
  a backwards or failed reading keeps the last value); `after` saturates;
  `expired` is exact and `NEVER` never expires; `remaining` is
  `deadline - now` or 0; `connect_timeout` is 0 once the deadline passed and
  otherwise in `1..=i32::MAX` (exact below that); `base <= jittered(base, r)
  <= 2 * base` (when `2 * base` fits) and equals `base + r` for `r <= base`.
- `semaphore`: lock invariant `out <= bound` (refinement of `Count`), proved
  at every write; `Permit::release` returns the units it held;
  `acquire`/`try_acquire` errors are typed (`try_acquire`: only `CLOSED`,
  `INVALID`, `FULL`).
- `mpsc`: lock invariant `count + reserved <= cap` (refinement of `Meta`);
  `try_send` fails only with `CLOSED`, `FULL` or `NO_MEMORY`; a failed send
  returns the message inside `SendError`.
- `joinset`: lock invariant `running <= limit` (refinement of `Running`).
- `flight`: `Turn::finish` returns the leader's own outcome to the leader and
  the published outcome to followers; `Turn::outcome` of a leader that never
  finished reports `ABANDONED`.
- `wait`: `grant(room)` grants at most `room`; `gave_up` classifies a park
  failure as `TIMEOUT` exactly when the deadline has passed.

Not proved (checked at run time instead, see findings 1, 4 and 11):
FIFO order, "every waiter is eventually served", "no message lost", that
`acquire` returns a permit of exactly `n` units, and that the queue length
equals `Meta.count`. The conformance binaries test these.

## Gaps against tokio

- No `select!`. A task waits on one thing at a time; combine a deadline with
  the wait instead. A two-channel select needs a runtime primitive that parks
  on several wait queues (not in the 0.2 runtime).
- No async: every wait parks the calling task (green threads), so code is
  written in direct style.
- Channels and cells carry bytes only (see above).
- `JoinSet` counts workers and collects `u64` results; it does not hold
  task handles, cannot abort a worker and does not return panics (Makoto
  has none: a fault ends the process).
- No full-duplex sockets across two tasks (host rule above).
- `Semaphore::acquire` of 0 units succeeds at once, even when closed.

## Language and checker findings (minimal reproductions)

Toolchain: `target/head-d5d61bd/kamotsu` (frozen 0.2). Each item gives the
smallest form that shows it and what this library does instead. None of
them is worked around by weakening a property; where a fact could not be
proved, it is checked at run time and the contract says less.

1. **A `with_lock` result carries no fact from the lock body's contract.**
   ```
   fn small(s: &mut St, k: u64) -> u64 ensures result <= k { ... }
   fn bump_cell(cell: &Shared<Mutex<St>>, k: u64) -> u64 uses thread ensures result <= k {
       let r: u64 = cell.with_lock(|s: &mut St| small(&mut s, k));
       r            // open: "no bounded linear refutation"
   }
   ```
   The same holds for a message moved in and handed back (`ensures result ==
   Some(msg)`: "unsupported vector value"). Lock bodies here return small
   status codes; callers branch on them and build every error outside the
   lock, so error contracts are proved; "a failed send hands back the same
   message" is not a contract clause; the sync conformance binary checks it
   (`refused_send`: a `try_send` refused as `FULL` and a `send` after the
   receiver closed both return the caller's exact bytes).
2. **A value whose type holds a `Shared` handle or a vector cannot pass
   through a `match` join** (K0207 "unsupported record or enum expression"):
   ```
   match self.cell { None => Err(fail(CLOSED)), Some(cell) => acquire_permit(&cell, n, d) }
   ```
   leaves the postcondition open, although both arms satisfy it. Every such
   dispatcher returns from inside the arm instead (`Some(cell) => { return
   acquire_permit(...); }`, tail `Err(fail(CLOSED))`).
3. **The length of a vector field reached through `&mut self` is lost after
   the first push**: `vec_try_reserve(&mut self.words, 4)` then four
   `vec_push` calls leaves pushes 2 to 4 open (also after `mem_replace`-ing
   the vector into a local). `Waiters` appends one 4-word entry with a
   single `vec_extend_from_slice`, and updates entries through a private
   helper that takes `&mut [u64]`.
4. **Lengths of a `Vec<Vec<u8>>` are not followed through `vec_push` or
   `mem_replace` of an element** (`vec_push(&mut v, e1); assert v.len() ==
   1;` is open). The channel queue guards each push with `q.len() <
   vec_capacity(&q)` and each removal with `q.len() > 0`; the capacity bound
   is the refinement of the scalar struct `Meta`, whose `count` mirrors the
   queue by construction.
5. **Integer `%` in a postcondition is unsupported** ("unsupported integer
   division or remainder"): `jittered` clamps the remainder explicitly so
   the bound follows linearly.
6. **A `with_lock` closure cannot capture a reference parameter**
   (`|s: &mut FlightState| publish(&mut s, &done)` with `done: &Outcome` is
   E0207). The flight copies the result outside the lock and moves the copy
   in.
7. **Destructured and matched bindings of a local are in-place aliases**
   (ch. 01 §8.4, E0661); a non-Copy field of a linear struct cannot be moved
   out after `let Turn { inner } = self;` or `match t { Turn { inner } =>
   ... }`. `Turn::finish` moves `self` into a `mut` local and `mem_replace`s
   the bytes out first. Moving a field out of a local struct (E0651) is done
   the same way.
8. **`len` is reserved** for arrays and slices (E0505 on `q.len()` for a
   user type): the method is `Waiters::count`.
9. **Linear values captured by a `task::spawn` closure are dropped when the
   spawn fails.** The front end accepts
   `task::spawn(move || work(slot))` with `slot: Slot` `#[linear]`
   (checked with a throwaway probe package); on `Err(AllocError)` the closure never runs and the
   slot is gone. With a linear `TcpStream` the socket handle leaks. This is
   a hole in the linearity guarantee; the join set works around it with
   `spawn_failed(id)`, but a stream captured this way cannot be closed.
   Suggested fix (language lane): return the closure's captures on failure,
   or refuse linear captures in `task::spawn`.
10. **No negative example can be written for a function whose only
    writable outcomes are identical**: a value holding `Shared<Mutex<_>>`
    can only be written with `cell: None`. So `clone` returns `Option<_>`
    (`None` for a detached handle) and every constructor takes a parameter
    whose zero value fails (`new(bound)`, `channel(cap)`,
    `oneshot(max_len)`, `flight(max_len)`, `join_set(limit)`).
11. **`Mutex`/`Atomic`/`Task` have no specification value**, so no public
    contract can mention the shared state. "Permits out ≤ bound", "queued +
    reserved ≤ capacity" and "running ≤ limit" are lock invariants
    (refinements of `Count`, `Meta`, `Running`), proved at every write inside
    the lock bodies, not clauses of `acquire`/`send`/`admit`.
12. **A container of linear values can never be consumed** (E0665, a
    `[Task<()>; N]` or `Vec<Task<()>>`), so `JoinSet` cannot hold task
    handles; it counts workers through linear slots.
13. **A spec function that matches on an enum payload is unsupported**
    ("unsupported logic function application"), and an enum error carried
    from a callee's `Err` could not be proved at the caller's return. Errors
    are structs (`NetError`, `WaitError`, `SendError`, `OneError`).
14. **`kamotsu test` aborts the whole run** (K0507 "os_connect requires
    checked native execution") as soon as one test or example reaches a net
    host operation, so socket behaviour is tested by the conformance
    binaries; the socket examples stop before the host (forged handle, empty
    window, empty host name).

15. **Code generator: a borrowed constant passed to `vec_extend_from_slice`
    is refused after the proofs succeed.**
    ```
    let mut v: Vec<u8> = vec_new();
    let ok: bool = vec_try_reserve(&mut v, 3);
    if ok { vec_extend_from_slice(&mut v, &socket::ALPN_H2); }
    ```
    passes the front end and proof replay, then `kamotsu build` stops with
    `error[C0101]: vec_extend_from_slice takes a shared slice`
    (`crates/makoto-cgen/src/emit_02.rs:805`: the argument does not lower to
    `Arg::Shared`). Passing `&ALPN_H2` to an ordinary function works natively
    (`socket::alpn_lists_follow_the_wire_format`). Workaround: copy the
    constant into a local (`let h2: [u8; 3] = socket::ALPN_H2;`). A borrow of
    an array literal (`&[2u8, 104, 50]`) is refused earlier, E0119.
16. **`--sanitize` cannot be used by any package that depends on this
    library**: it requires a native harness for every example of every
    dependency, and 110 of the library's examples have no native form
    (K0506: values holding `Shared<Mutex<_>>`, linear results, manufactured
    linear handles). The run stops with K0102 after the ASan pass and before
    TSan (see "Conformance").

## Host runtime observations

No host runtime misbehaviour was found. Facts the library depends on, read
from `crates/makoto-cgen/src/host_net.c` and `rt_sched.c` and confirmed on
loopback:

- Error statuses are negative host errno values. On this macOS host a TLS
  failure is `-100` (Darwin `EPROTO`; Linux would report `-71`). Callers
  should branch on `kind`, not on `status`.
- `os_tls_client`/`os_tls_server` pin TLS 1.3 (`tls_context`, host_net.c
  323). A failed upgrade closes the socket (`upgrade_failed`, line 353); the
  library's linear handle is consumed by the upgrade call either way.
- `os_tls_client` with an IP literal verifies the IP SAN and sends no SNI
  (`client_bind`, line 338); with a name it verifies the DNS SAN and sends SNI.
- `os_tls_server` with a nonempty ALPN list refuses a client that offers no
  ALPN or no common protocol (line 575: `alpn_len && !len`). A server that
  wants ALPN to be optional must pass an empty list.
- TLS 1.3 client-certificate rejection reaches the client after its
  handshake completed: observed `handshake ok`, then `read error kind 3
  status -100` (rogue or missing client certificate). A client must not take
  a completed handshake as proof that the server accepted it.
- One blocking operation per handle (`-EBUSY` otherwise); `os_send` of 0
  bytes is `-EINVAL`, so `write_all` of an empty slice returns `Ok(0)`
  without a host call.
- `task_park` is fatal outside a task; `main` runs as the root task, so the
  binaries may wait in `main` (rt_sched.c 947).

## Conformance

```sh
BIN=target/toolchain sh libraries/tokio/conformance/run.sh
```

The script builds `names/`, `tls/` and the peer, makes the test certificates
and runs the checks below. `CHECKED=1` checks contracts while the programs
run. `SANITIZE=1` adds the address and undefined behavior sanitizers. It needs
`openssl` and `curl`.

- `names_corpus.sh NAMES PEER [SEED CASES]` compares the name and certificate
  checks of `tls_names` with `peer/`, a reference that uses only the standard
  library. It was ported from the Python model of webpki in
  `names_corpus.py` at revision 924fb0a69 and draws the same random cases.
  `peer/webpki.txt` is webpki's own table. `cases/inet_pton.gz` holds the
  answers of macOS's `inet_pton` for the 20,037 hosts of the default corpus
  (seed 1), which the same Python file recorded through `socket.inet_pton`.
- `tls_matrix.sh TLS PEER CERTIFICATES` runs 46 cases against the `openssl`
  command, curl and the program itself. See below.
- `echo_clients.sh ECHO PEER [WAVES]` runs waves of 64 concurrent clients
  against `echo/`.

`build.sh` builds one program for the scripts of `tokio`, `actix_web`, `tonic`,
`reqwest` and `websocket`. The package driver refuses the `[runtime]` table of
a manifest. `build.sh` leaves it out of the copy that it builds, so the
programs run with the fixed settings of the self-hosted runtime: a thread for
each task and at most 127 handles.

The self-hosted compiler refuses `echo/` and `sync/`, because a task cannot
capture a `TcpStream` or a `Slot`. Both need the native `kamotsu`. `run.sh` says
that they did not run. With `ECHO=PROGRAM` it runs the clients against a native
build of `echo/`, which passed with 3 waves of 64 clients. `sync/` was not run
when the scripts were written.

The TLS cases need `curl` and the OpenSSL that `pkg-config` names. The curl of
macOS (LibreSSL 3.3.6) cannot read the request for a client certificate that
OpenSSL 4 sends, also when `openssl s_server` sends it. The case "curl
--http1.1 (client cert, TLS 1.3 negotiated)" does not run then and the script
prints NOT RUN. Set `PKG_CONFIG_PATH` to the `pkgconfig` directory of OpenSSL
3.5 to run all 46.

On the current sources one of the 46 cases fails, "tls_server_no_client_auth:
s_client without cert", with status -22, and `run.sh` exits 1.
`TcpStream::tls_server_no_client_auth` always returns -EINVAL, because it calls
`os_tls_server` with no client roots and the runtime refuses that. A fix that
calls `os_tls_server_no_client_auth` is prepared but not applied.

Two expectations differ from those of `tls_matrix.py`:

- A certificate without a SAN and a partial wildcard (four cases) were refused
  by `tls_names` after the handshake, with status 0. The runtime now makes
  OpenSSL refuse them in the handshake, with status -100. Either status passes.
- `openssl s_client -verify_hostname localhost.` ended with verify code 62.
  OpenSSL 4 refuses the option and prints nothing. Either passes.

The rest of this section and the tables of checks further down record the
runs of 2026-12-18 and 2026-12-19. The Python programs that they name are at
revision 924fb0a69.

Toolchain `K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu`,
run from `libraries/tokio` on 2026-12-18 (shared machine, load ~340-385).

### Library check

```
$K --package . check
  Makotoc  proof replay accepted all 1183 obligations (makoto-linear/4)
  Kamotsu  check passed: 295 functions, 1 spec functions, 0 lemmas, 172 examples
```

### Library tests and examples

```
$K --package . test --native --world conformance/world.json
  Interpreter  183 of 183 tests and examples passed
  Native  73 agree with the interpreter, 0 disagree, 110 not run natively
```
All 11 `#[test]`s run natively and agree. The 110 examples not run natively
are K0506 (see finding 16). `conformance/world.json` supplies clock readings
for the `deadline` examples.

### Sync stress (`conformance/sync`, binary `tokio_sync_conformance`)

```
(cd conformance/sync && $K --package . build)   # 1355 obligations accepted, linked
conformance/sync/target/debug/tokio_sync_conformance
  semaphore tasks=64 served=12800 max_held=5 bound=5 over=0 free_after=5 queued_after=0
  spawn_and_join tasks=10000 limit=256 results=20000 duplicates_or_missing=0 lost=0 running_after=0
  channel producers=16 sent_each=2000 received=32000 out_of_order=0 max_queued=8 cap=8 send_failures=0
  oneshot rounds=1000 delivered=1000 bad=0
  flight callers=32 leaders=1 followers=31
  refused_send full_hands_back=true closed_hands_back=true
  failed_checks 0                                   (exit 0, about 7 s wall)
```
Run 12 times in total (9 before `refused_send` was added, 3 after), all
`failed_checks 0`, exit 0. What each line checks:
- semaphore: 64 tasks x 200 rounds, each holds 1..5 units of a bound-5
  semaphore across a yield; a mutex gauge records the most units held at
  once (`max_held <= bound`, `over=0`), every request is served, and all
  units are back and nobody is queued at the end.
- spawn_and_join: 10,000 tasks through a join set of limit 256; every id
  reports exactly once (`results` counts 20,000 words = 10,000 (id, value)
  pairs), no slot is lost, nothing is still running.
- channel: 16 producers x 2,000 messages into a capacity-8 channel; every
  message arrives once, in per-producer order, and the queue never holds
  more than 8.
- oneshot: 1,000 cells, each value delivered exactly once.
- flight: 32 concurrent callers; leaders >= 1 and every other caller follows.
  One run of the nine reported `leaders=3 followers=29`: callers that
  arrive after a result is published start a fresh flight (the freshness
  rule of `FreshFlight`), which the check allows.
- refused_send: a refused send hands the caller's exact message back.

Sanitizers:
```
(cd conformance/sync && $K --package . test --native --sanitize --world ../world.json)   # before refused_send was added
  Interpreter  184 of 184 tests and examples passed
  Native  running asan instrumentation
  Native  test main::small_stress_agrees ... agrees with the interpreter
  Native  74 agree with the interpreter, 0 disagree, 110 not run natively
  error[K0102]: asan requires a nonempty suite with a native harness for every case
```
So `small_stress_agrees` (the stress at 1/10 scale: 64x20 semaphore rounds,
1,000 spawns, 16x200 messages, 100 one-shots, 32 flight callers) ran under
ASan without a report, but kamotsu refuses to complete the sanitizer run
and TSan never starts (finding 16). TSan coverage is therefore missing.

### 64-client loopback echo (`conformance/echo`)

```
(cd conformance/echo && $K --package . build)   # 1220 obligations accepted, linked
/opt/homebrew/bin/python3.12 conformance/echo_clients.py conformance/echo/target/debug/tokio_echo_conformance 3
  wave 0: 64 concurrent clients, 3455496 bytes, 64 identical echoes
  wave 1: 64 concurrent clients, 2909701 bytes, 64 identical echoes
  wave 2: 64 concurrent clients, 5731122 bytes, 64 identical echoes
  server: served 192 bytes 12096319 failures 0
  clients sent 12096319 bytes; server echoed 12096319; client failures 0
  PASS
/opt/homebrew/bin/python3.12 conformance/echo_clients.py conformance/echo/target/debug/tokio_echo_conformance 10
  server: served 640 bytes 35862808 failures 0
  clients sent 35862808 bytes; server echoed 35862808; client failures 0
  PASS
```
Each wave releases 64 clients at once from a barrier; each sends a random
payload (1 B to 256 KiB, random chunking, written from a second thread while
reading), half-closes, and compares the echo byte for byte. The server
accepts with a 60 s deadline, runs each connection in a task admitted by a
join set (limit 128) with 10 s per-operation deadlines, and joins them all.

### TLS matrix (`conformance/tls`)

Test PKI (throwaway, P-256, generated locally, deleted afterwards):
```
sh conformance/make_certs.sh target/tls      # ca, server (SAN DNS:localhost, IP:127.0.0.1),
                                             # client, other-ca, rogue (client cert from other-ca)
(cd conformance/tls && $K --package . build)    # 1255 obligations accepted, linked
/opt/homebrew/bin/python3.12 conformance/tls_matrix.py conformance/tls/target/debug/tokio_tls_conformance target/tls
  18 of 18 TLS cases passed
```
OpenSSL 4.1.1 (`/opt/homebrew/bin/openssl`); curl 8.7.1 (`/usr/bin/curl`,
LibreSSL 3.3.6). The script prints every command; the cases and what was
observed:

| # | case | observed |
|---|------|----------|
| 1 | Makoto client (verify `localhost`) -> `openssl s_server -tls1_3 -alpn h2 -CAfile ca.pem -Verify 1 -verify_return_error -rev -naccept 1` | `handshake ok`, `alpn h2 peer_certificate_bytes 399`, `reply gnip` |
| 2 | same, verify `127.0.0.1` (IP SAN) | same |
| 3 | `openssl s_client -tls1_3 -alpn h2 -CAfile ca.pem -cert client.pem -key client.key -verify_return_error -servername localhost` -> Makoto server requiring client certs | `conn handshake ok alpn h2 peer_certificate_bytes 385`, line echoed, `server served 1 failed 0` |
| 4 | `curl -v --http1.1 --cacert ca.pem --cert client.pem --key client.key --resolve localhost:P:127.0.0.1 https://localhost:P/` -> Makoto server (ALPN h2+http/1.1) | `SSL connection using TLSv1.3`, body `hello`, server `alpn http/1.1` |
| 5 | Makoto client -> Makoto server, mutual TLS, ALPN h2 | both sides `handshake ok`, `alpn h2`, `reply ping`, server sees the client certificate |
| 6 | NEG client trusts `other-ca.pem` -> s_server / -> Makoto server | `handshake error kind 3 status -100` (both) |
| 7 | NEG Makoto client without a certificate -> s_server `-Verify 1` / -> Makoto server | client `handshake ok` then `read error kind 3 status -100`; server `conn handshake error`, served 0 |
| 8 | NEG `s_client` / `curl` without a certificate -> Makoto server | s_client: `tlsv13 alert certificate required`; curl exit 56; server served 0 failed 1 |
| 9 | NEG client certificate signed by `other-ca` -> Makoto server | client `read error kind 3 status -100`; server served 0 |
| 10 | NEG verify `wrong.test` (s_server) / verify `127.0.0.2` (Makoto server) | `handshake error kind 3 status -100` |
| 11 | NEG ALPN mismatch: Makoto client requiring h2 -> s_server `-alpn http/1.1`; `s_client -alpn http/1.1` -> Makoto server h2; Makoto h2 -> Makoto http/1.1 | client `handshake error kind 3`; s_client `tlsv1 alert no application protocol`; server served 0 |
| 12 | NEG plaintext HTTP to the Makoto TLS server | connection reset, server served 0 |

Every negative fails closed: no application byte is exchanged and the
Makoto side reports `kind 3` (`HOST`) with the host status.

macOS's `/usr/bin/curl` refuses the `--tlsv1.3` option itself ("not
built-in", exit 4); without it curl negotiates TLS 1.3 (shown by `-v`) and
the Makoto server accepts nothing older, so case 4 checks the `-v` line.

## Review findings (REVIEW/protocols/REPORT.md, closed 2026-12-19)

Toolchain: frozen `K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu`,
witness store `XDG_CACHE_HOME=<package>/target/xdg-cache`.

### F1 (medium): an empty trust input failed open — closed

Where it was: `crates/makoto-cgen/src/host_net.c` `mk_os_tls_client` calls
`SSL_CTX_set_default_verify_paths` when `ca_len == 0`, and `mk_os_tls_server`
sets no `SSL_VERIFY_PEER` when `ca_len == 0`. The tokio wrappers passed empty
slices straight through.

Fix (in tokio, before the host is called):
- `tls_client` refuses `roots.len() == 0` (closes the socket, `INVALID`);
  `connect_tls` refuses it before connecting (`INVALID`, -EINVAL).
- `tls_server` refuses `client_roots.len() == 0` (closes the socket,
  `INVALID`). New `tls_server_no_client_auth` is the explicit form of a
  server that asks for no client certificate.
- Proved in the contracts (`src/socket.spec.mkt`):
  `is_ok(result) ==> roots.len() > 0` and
  `roots.len() == 0 ==> match result { Ok(_) => false, Err(e) => e.kind == INVALID }`
  on `tls_client` (and with `e.status == EINVAL` on `connect_tls`), and the
  same with `client_roots` on `tls_server`.
- Host-side change wanted (compiler lane owns `makoto/crates`; not edited
  here): in `mk_os_tls_client` return `-EINVAL` when `ca_len == 0` instead of
  calling `SSL_CTX_set_default_verify_paths`; if a system store is ever
  wanted, add an explicit operation that loads one fixed path with
  `X509_STORE_load_file`, so the environment cannot change the trust set. In
  `mk_os_tls_server`, make a separate operation (or flag) for "no client
  authentication" and return `-EINVAL` for `ca_len == 0` otherwise. The same
  applies to `os_tls_verified` (`tls_upgrade` with `verified`), which always
  uses the default store.
- `reqwest` calls `os_tls_client` directly (not through tokio); its own
  `rq_tls` contract already requires `roots.len() > 0` for `Ok`.

Tested:
- `REVIEW/protocols/tls/tls_review.py` (39 cases): before the fix 2 FAIL rows
  (`empty roots, SSL_CERT_FILE=ca.pem` accepted; `CLIENT_CA file that is
  empty` served an anonymous client); after it 0 FAIL, both rows refused
  with `kind 4 status -22`. Logs: `REVIEW/protocols/tls/lane-fixes/`.
- `conformance/tls_matrix.py`: 18 of 18 after the fix (driver: CLIENT_CA `-`
  now selects `tls_server_no_client_auth`, a named file `tls_server`).

### F2 (low): CN fallback and partial wildcards in name checks — closed

Where it was: `host_net.c` `client_bind` calls `SSL_set1_host` without
`SSL_set_hostflags`, so OpenSSL consults the subject CN when there is no DNS
SAN and accepts partial wildcards (`f*.example.test`).

Fix (in tokio; `makoto/crates` not edited):
- New module `tls_names` (`src/tls_names.mkt`, `.spec.mkt`): rustls-webpki
  0.103.16's `is_valid_dns_id` / `presented_id_matches_reference_id` /
  `verify_dns_names` rules, a DER walk to the subject alternative names, and
  `host_kind` (IPv4 / IPv6 / DNS / invalid). Public: `dns_id_matches`,
  `host_kind`, `leaf_dns_verdict`, constants `HOST_*`, `NAME_OK`, `E_*`.
- `tls_client` refuses (`INVALID`, before any TLS host call) a host that is
  neither an IP literal (forms that are subsets of what inet_pton accepts)
  nor a valid webpki reference DNS name. After the host's handshake to a DNS
  name it reads the leaf (`os_tls_peer_der`, at most 16 KiB of DER, on the
  stack of the private `peer_names`) and requires a matching `dNSName`;
  otherwise it closes the socket and returns `HOST` with status 0. IP hosts
  keep the host's check, which uses IP SANs only. The accepted set is
  OpenSSL's ∩ webpki's.
- Proved: memory and arithmetic safety of the DER walk and both parsers; and
  in `dns_id_matches`'s contract the no-partial-wildcard property:
  `result ==> (presented[0] != '*' ==> no '*' anywhere)` and
  `result ==> (presented[0] == '*' ==> presented[1] == '.' && no '*' after)`.
  "The subject CN is never consulted" is by construction (no code reads the
  subject) and tested; it is not a contract clause.
- Stricter than webpki in one place: a malformed GeneralName after the
  matching entry refuses (webpki stops at the first match). Kept; listed
  under "Decisions for the owner" with the exact case.
- Host-side change wanted (compiler lane): in `client_bind`, before
  `SSL_set1_host`, `SSL_set_hostflags(ssl, X509_CHECK_FLAG_NEVER_CHECK_SUBJECT
  | X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS)`; and in `tls_upgrade`
  (`os_tls_verified`) too. tokio's check can stay as defence in depth.
- `reqwest` had its own copy of this rule set (`rq_names`) because it calls
  `os_tls_client` directly. The reqwest lane now calls `tls_names::host_kind`
  and `tls_names::leaf_dns_verdict` and deleted its copy; with
  `tls_client_handle` (below) it can drop its own `os_tls_client` call, so
  the trust rule and the name check live only in tokio.

Tested:
- `REVIEW/protocols/tls/tls_review.py`: the two F2 DIFFERS rows (CN-only,
  partial wildcard) are now refused (`kind 3 status 0`); one DIFFERS row
  remains, `localhost.` (trailing dot), which OpenSSL refuses: fails closed,
  as before. Log `REVIEW/protocols/tls/lane-fixes/tls_review-after-f1-f2.log`.
- `conformance/tls_matrix.py`: 31 of 31 (the 18 earlier cases, 4 F1 cases, 9
  F2 cases: CN-only and partial wildcard refused with status 0, wildcard and
  case-insensitive names accepted, two-label and bare-domain wildcard uses
  refused, `127.1` and `local_host-` refused as INVALID).
- `conformance/names_corpus.py` with the harness `conformance/names`
  (`tokio_names_conformance`): 46,535 records, 0 disagree, harness exit 0:
  webpki's own `PRESENTED_MATCHES_REFERENCE` table (110 cases, parsed from
  the local cargo registry), 20,000 random name pairs against a Python port
  of webpki (the port is itself checked against the table), 20,036 host
  strings against strict RFC 4291 / dotted-quad references, 234 verdicts on
  13 openssl-made certificates (SANs read back by `openssl x509 -ext`), 12
  duplicate-SAN certificates, 927 truncations and 5,200 mutations. Against
  this Mac's inet_pton: unsafe 0 (tokio never calls a string an address that
  the platform does not); stricter 13 (leading-zero quads, zone ids, which
  tokio refuses before the handshake).

### Checks after F1 and F2 (2026-12-19, frozen compiler, load 25-140)

| command (from `libraries/tokio`) | result [2026-12-18] |
|---|---|
| `$K --package . check` | 1627 obligations, 314 functions, 1 spec function, 182 examples, nothing open [1183, 295, 172] |
| `$K --package . test --native --world conformance/world.json` | interpreter 193 of 193; native 79 agree, 0 disagree, 114 not run natively (K0506) [183; 73/110] |
| `(cd conformance/tls && $K --package . build)` | 1700 obligations, linked [1255] |
| `sh conformance/make_certs.sh target/lane/certs` then `python3.12 conformance/tls_matrix.py conformance/tls/target/debug/tokio_tls_conformance target/lane/certs` | 31 of 31 TLS cases passed [18 of 18] |
| `sh ../REVIEW/protocols/tls/make_pki.sh target/lane/pki` then `python3.12 ../REVIEW/protocols/tls/tls_review.py target/lane/pki` | 39 cases, 0 must-fail contradictions, 1 difference (trailing dot, fails closed) [2 FAIL, 3 DIFFERS] |
| `(cd conformance/sync && $K --package . build)` and run | 1799 obligations; `failed_checks 0` [1355] |
| `(cd conformance/echo && $K --package . build)` and `python3.12 conformance/echo_clients.py conformance/echo/target/debug/tokio_echo_conformance 3` | 1665 obligations; 192 connections, 12,096,319 bytes echoed, PASS [1220] |
| `(cd conformance/names && $K --package . build)` and `python3.12 conformance/names_corpus.py` | 1649 obligations; 46,535 records agree, 0 disagree, harness exit 0 (new) |

The certificates and keys under `target/lane` are throwaway test material and
are deleted after the run.

### tls_client_handle (2026-12-19, requested by the reqwest lane)

Why: reqwest's keep-alive pool holds raw handles, because no std collection
can hold a linear `TlsStream` (E0665). So it made its own `os_tls_client`
call. Now it can call this function, and the trust rule (F1) and the name
check (F2) live only in tokio.

```
pub fn tls_client_handle(handle: i64, host: &[u8], roots: &[u8], cert_chain: &[u8], key: &[u8], alpn: &[u8], require_alpn: bool, deadline_ms: u64) -> Result<i64, NetError>
    uses net, time
    ensures match result {
        Ok(h) => h == handle && h > 0,
        Err(e) => 1 <= e.kind && e.kind <= 5 && -4095 <= e.status && e.status <= 0,
    }
    ensures match result { Ok(_) => true, Err(e) => e.kind != EOF }
    ensures handle <= 0 ==> match result { Ok(_) => false, Err(e) => e.kind == INVALID && e.status == EBADF }
    ensures is_ok(result) ==> roots.len() > 0
    ensures roots.len() == 0 ==> match result { Ok(_) => false, Err(e) => e.kind == INVALID }
    ensures handle > 0 && roots.len() == 0 ==> match result {
        Ok(_) => false,
        Err(e) => e.kind == INVALID && e.status == EINVAL,
    }
    ensures host.len() == 0 ==> match result { Ok(_) => false, Err(e) => e.kind == INVALID }
    ensures is_ok(result) ==> 1 <= host.len() && host.len() <= 253;
```
Examples (handle 0, so no host call is reached, K0507):
`tls_client_handle(0, [104], [1], [], [], [], false, 5)` admits
`Err(NetError { kind: INVALID, status: -9 })` and forbids `Ok(0)`;
`tls_client_handle(0, [], [], [], [], [], false, 5)` forbids
`Err(NetError { kind: HOST, status: 0 })`.

What it does, in this order (one body: `TcpStream::tls_client` destructures
`self`, calls this function and wraps `Ok(h)` as `TlsStream { handle: h }`):
1. `handle <= 0`: `Err(INVALID, -EBADF)`, no host call at all.
2. Empty `roots`: closes the handle, `Err(INVALID, -EINVAL)`.
3. `tls_names::host_kind(host)` is `HOST_INVALID`, or the client identity is
   half given, or the ALPN list is malformed (or empty with
   `require_alpn`): closes the handle, `Err(INVALID, -EINVAL)`.
   Steps 2 and 3 close the handle with `os_net_close` and make no TLS host
   call.
4. `os_tls_client(..)`. If it fails, the host has already closed the socket:
   `Err(TIMEOUT or HOST, host status)`.
5. For a DNS host: the leaf must carry a `dNSName` that matches under
   webpki's rules (`leaf_dns_verdict`). Otherwise the handle is closed and
   the result is `Err(HOST, 0)`, or `Err(HOST, status)` if reading the leaf
   failed. With `require_alpn`, no ALPN selected closes the handle and
   returns `Err(NO_ALPN, 0)`.
6. `Ok(handle)`: the same handle, now a TLS stream. Use the `os_*` net calls
   on it (`os_send`, `os_recv`, `os_tls_alpn`, `os_tls_peer_der`,
   `os_shutdown`) and close it with `os_net_close`.

Ownership: the call owns `handle`. After any `Err` the caller must neither
use nor close it. The one exception is `handle <= 0`, which was never a
handle. The matrix closes the handle a second time after each failure and
gets -EBADF, which shows the upgrade had already closed it.

What is proved and what is tested:
- Proved by the contract: refusal of empty roots, with the exact status
  when the handle is positive. Refusal of an empty host, and of any host
  longer than 253 bytes (no success outside 1..253). The error ranges, and
  that a success returns the same handle.
- Not expressible: "host_kind says INVALID ==> INVALID". `host_kind` is an
  executable function, and specs cannot call it (E0601, probed). It holds by
  the order of the code above, and the matrix tests it (`127.1`).
  `tls_names::host_kind` gained
  `ensures result != HOST_INVALID ==> 1 <= host.len() && host.len() <= 253`
  (helpers `dns_id_valid` and `ipv6_literal` gained the length facts).

TLS matrix section 13 (all through `tls_client_handle`, driver mode
`rawclient`, which uses `os_connect` and then only `os_*` calls):

| case | observed |
|---|---|
| good leaf, s_server `-Verify 1 -alpn h2`, client certificate | `handshake ok`, `raw handle returned unchanged`, `alpn h2`, `reply gnip` |
| NEG no roots with `SSL_CERT_FILE=ca.pem`; NEG an empty roots file | `handshake error kind 4 status -22`, `handle after failure: close -9` |
| NEG CN-only leaf, verify `localhost` | `handshake error kind 3 status 0`, close -9 |
| NEG partial wildcard `f*.example.test`, verify `foo.example.test` | `kind 3 status 0`, close -9 |
| NEG wrong host `wrong.test` | `kind 3 status -100`, close -9 |
| NEG invalid host `127.1` | `kind 4 status -22`, close -9 |
| NEG ALPN h2 required, s_server without ALPN | `kind 5 status 0`, close -9 |
| client certificate accepted by the Makoto server requiring client certs | `reply ping`, `server served 1 failed 0` |
| NEG client certificate from another CA; NEG no client certificate (Makoto server) | no reply; `server served 0 failed 1` |

All three failure paths are covered, and each leaves the handle closed: the
refusal before the call (`-22`), the host's failure (`-100`), and the check
after the handshake (`status 0`, `NO_ALPN`). (A Makoto server or
`s_server -alpn http/1.1` with no ALPN in common sends a fatal alert, kind 3
status -100. So the `NO_ALPN` path needs a server that ignores ALPN.)

Trailing dot, point (b) (`localhost.` against a leaf with `DNS:localhost`):
- tokio's layer accepts it, as webpki does. The names corpus prints
  `host_kind("localhost.")` = 1 (DNS) and
  `leaf_dns_verdict(DNS:localhost leaf, "localhost.")` = 0 (`NAME_OK`).
- The host refuses it. The frozen compiler's host passes the name unchanged
  to `SSL_set1_host`. The OpenSSL it links statically is 3.5.10
  (`/opt/homebrew/opt/openssl@3`, makoto-cgen `OPENSSL_ROOT`, version string
  in the binary). That OpenSSL's `X509_check_host` does not strip the dot,
  so certificate verification fails inside the handshake, which returns
  -EPROTO (-100 on macOS). `tls_names` never runs, because its refusals
  carry status 0.
- OpenSSL 3.5's own CLI refuses it the same way:
  `openssl s_client -verify_hostname localhost.` reports
  `Verify return code: 62 (hostname mismatch)`. `-verify_hostname localhost`
  gives `0 (ok)`. Both are matrix section 14. OpenSSL 4.1.1's s_client exits
  1 before connecting.
- A caller of `tls_client` or `tls_client_handle` sees a refusal:
  `Err(HOST, -100)`, handle closed. This is stricter than webpki and fails
  closed. `tls_review` still shows it as its one DIFFERS row. Your record
  ("refused, stricter than webpki") is right, and the refusing layer is
  OpenSSL's hostname check in the host, not tokio.

Host change seen in the compiler lane's working tree (not in the frozen
compiler). `crates/makoto-cgen/src/host_net.c` was modified at 10:50 today.
It now refuses `ca_len == 0` in `os_tls_client` (D-208), and `client_bind`
sets `X509_CHECK_FLAG_NEVER_CHECK_SUBJECT |
X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS` (D-209). Those are the two host wishes
of F1 and F2. The frozen `head-d5d61bd` was built 2026-12-18 17:55 and
embeds the older file (`include_str!`), so every run here uses the old host.
A compiler built with the new file would refuse the CN-only and
partial-wildcard leaves inside the handshake (`kind 3 status -100`) before
`tls_names` runs. The matrix rows that expect `kind 3 status 0` (sections 12
and 13) would then need their expected status changed. Both stay refusals.

### Checks after tls_client_handle (2026-12-19, frozen compiler)

The scratch copy was `target/scratch-raw/tokio`; the copy into `src/` and
`conformance/` was one `cp` at 11:29:06 JST. Files:
- `src/socket.mkt`, `src/socket.spec.mkt`, `src/tls_names.mkt`,
  `src/tls_names.spec.mkt`
- `conformance/tls/src/main.mkt`, `conformance/tls_matrix.py`,
  `conformance/names_corpus.py`

The same commands ran on the scratch copy first (all passing at 11:28) and
then on the real package (11:29:11 to 11:30:23), with
`XDG_CACHE_HOME=target/lane-raw/real-run/xdg-cache`:

| command (from `libraries/tokio`) | result [after F1/F2] |
|---|---|
| `$K --package . check` | 1677 obligations, 315 functions, 1 spec function, 185 examples, nothing open [1627, 314, 182] |
| `$K --package . test --native --world conformance/world.json` | interpreter 196 of 196; native 82 agree, 0 disagree, 114 not run natively [193; 79] |
| `$K --package conformance/tls build` | 1763 obligations, linked [1700] |
| `sh conformance/make_certs.sh target/lane-raw/real-run/certs` then `python3.12 conformance/tls_matrix.py conformance/tls/target/debug/tokio_tls_conformance target/lane-raw/real-run/certs` | 46 of 46 TLS cases passed [31 of 31] |
| `sh ../REVIEW/protocols/tls/make_pki.sh target/lane-raw/real-run/pki` then `python3.12 ../REVIEW/protocols/tls/tls_review.py target/lane-raw/real-run/pki conformance/tls/target/debug/tokio_tls_conformance` | 39 cases, 0 must-fail contradictions, 1 difference (trailing dot, `kind 3 status -100`) [same] |
| `$K --package conformance/names build` then `python3.12 conformance/names_corpus.py conformance/names/target/debug/tokio_names_conformance` | 1699 obligations; 47,540 records agree, 0 disagree, harness exit 0 [1649; 46,535] |

Sync stress and the 64-client echo were not re-run: they use no TLS code.
The certificates and keys were deleted after the run.

## Decisions for the owner

(a) A malformed GeneralName after a matching `dNSName` refuses. webpki
accepts it.
- The exact case is in the names corpus (`decision-a`):
  1. Make a certificate with
     `openssl req -x509 -newkey ec -pkeyopt ec_paramgen_curve:P-256 -subj /CN=mm -addext subjectAltName=DNS:localhost,DNS:abcd`.
  2. Change the second GeneralName `82 04 61 62 63 64` in place to
     `82 05 61 62 63 64`. Its length is overstated by one, so it runs past
     the end of the GeneralNames SEQUENCE; every enclosing length is
     unchanged.
  3. Check it against the reference `localhost`.
- tokio: `leaf_dns_verdict` = -3 (`E_CERT_MALFORMED`), so
  `tls_client`/`tls_client_handle` return `Err(HOST, 0)`.
- rustls-webpki 0.103.16 (`verify_dns_names`, a `find_map` over the names)
  stops at the first match and accepts. The corpus's first-match walker
  prints 0.
- With the malformed entry before the match, both refuse (-3).
- The reqwest lane found this. The rule is documented in
  `src/tls_names.spec.mkt` lines 27-28.
- Kept as is: a certificate whose SAN cannot be parsed is refused whole.
  The owner may choose webpki parity instead, which means stopping the
  walk at the first match.

(b) A trailing-dot host (`localhost.`) is refused, by OpenSSL in the host
and not by tokio (see "tls_client_handle" above). Webpki parity would mean
removing one trailing dot from a DNS host before `os_tls_client`. tokio's
`leaf_dns_verdict` already accepts both forms. That would change behaviour,
so it is not done.
