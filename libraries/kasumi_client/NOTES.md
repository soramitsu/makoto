# kasumi_client: the typed Kasumi client for the Niue services (Makoto 0.2)

New library (plain directory, untracked), lane `tonic` + `kasumi_client`, started
2026-12-19. Depends on `tonic` (gRPC over `h2` and `tokio` TLS), `kasumi_proto`
(wire messages), `serde_json` (reader), `prost`, `tokio`, `h2`, `sha2`.
Capabilities: `io alloc net time thread rand` (a dependent must grant them).

## Public API (replaces the services' `pending_kasumi*` placeholders)

Every function takes byte buffers and scalars and returns `kc_check::Answer`, a
`Copy` record of scalars:

| field | meaning |
| --- | --- |
| `ok` | true exactly when `kind == A_OK` |
| `kind` | `A_OK` 0, `A_RPC` 1 (gRPC failure), `A_INVALID` 2 (response failed the client's checks), `A_LOCAL` 3 (refused before sending), `A_BUSY` 4 (not sent: no connection slot in time), `A_UNKNOWN` 5 (write outcome unknown), `A_CONFLICT` 6, `A_REJECTED` 7 (write rejected, settled by its receipt) |
| `grpc` | gRPC code (tonic numbering), 0 on success |
| `db` | Kasumi `ErrorCode` 1..16 (`E_INVALID_ARGUMENT` .. `E_AUDIT_UNAVAILABLE`, `kasumi_types` order) from `grpc-status-details-bin`, or of a rejection; 0 none |
| `sent`, `refused` | the request may have reached the server; the server provably did not process it (GOAWAY / REFUSED_STREAM) |
| `revision`, `count`, `policy_epoch`, `schema_epoch` | per function (receipt revision, rows, admitted epochs, document version) |
| `start`, `end` | the span of the output buffer `out` the function describes (JSON payload, document body, whole message) |

Connection (`kc_rpc`):

- `connect(host, port, server_name, authority, roots_pem, cert_chain_pem, key_pem, pins, bearer_token, workers) -> Option<Client>`
  (two pools, writes and reads, `workers` connections each, queue 64; 5 s TCP+TLS;
  ALPN h2 required; `roots` must not be empty; `pins` 32-octet SHA-256 digests of
  the server leaf, may be empty); `close(&Client) -> bool`.

Low-level calls, no retries, the Rust `KasumiClient` checks (`kc_rpc`); `deadline`
is absolute steady-clock milliseconds (`tokio::deadline`), `deadline::NEVER` for none:

- `read_snapshot(c, request_json, max_json, deadline, out)` - strict envelope; `[start,end)` = JSON.
- `query(c, request_json, limit, max_wire, deadline, out)` - strict QueryResponse + row checks; `revision`, `count`.
- `get(c, collection, id, deadline, out)` - `count` 0 (absent) or 1; `revision` = version; `[start,end)` = body JSON.
- `mutate(c, batch_json, targets, deadline, out)` - WriteReceipt checked against `targets`; `revision`, `count`.
- `admit_capacity(c, request_json, tenant, digest, deadline, out)` - `revision`, `policy_epoch`, `schema_epoch`.
- `receipt(c, idempotency_key, tenant, incarnation, principal, digest, targets, deadline, out)` -
  no receipt: `revision == 0 && db == 0`; committed: `revision`; rejected: `db`.
- `other(c, rpc, request, max_json, deadline, out)` with `RPC_BEGIN_STAGED`,
  `RPC_APPEND_STAGED`, `RPC_FINALIZE_STAGED`, `RPC_STOP_STAGED`, `RPC_STAGED_STATUS`,
  `RPC_READ_RESTORE_LINEAGE`, `RPC_READ_CHANGE_FEED`, `RPC_OPEN_SNAPSHOT_LEASE`,
  `RPC_READ_SNAPSHOT_PAGE`, `RPC_SCAN_SNAPSHOT_PAGE`, `RPC_CLOSE_SNAPSHOT_LEASE`,
  `RPC_COLLECTIONS`.

The services' retry rules (`kc_state`):

- niue-core / niue-fi-core backend (`KasumiState`): `read_snapshot(c, request_json, max_json, out)`,
  `query(c, request_json, limit, max_wire, out)`, `admit_capacity(c, request_json, tenant, digest, out)`,
  `mutate(c, batch_json, &Original, out)`, `lookup_receipt(c, &Original, deadline, out)`.
- kyc-vault: `mutate_conditional(c, batch_json, &Original, out)`; its reads and staged
  calls are `kc_rpc` calls with a 5 s deadline (reads) or none (staged).
- operator-gateway: `kc_rpc::read_snapshot` and `kc_rpc::mutate` with 5 s deadlines, no retries.
- `Original { idempotency_key, tenant, incarnation, principal, digest, targets }`.

Pure helpers (`kc_check`): `error_code(name)`, `database_code(details)`,
`is_transient(a)`, `is_capacity(a, read)`, `is_audit_capacity(a)`, `pause_ms(attempt, r)`,
`name_ok`, `path_ok`, `push_target(out, collection, id)`, `targets_ok`,
`check_write_receipt`, `check_receipt`, `check_admission`, `fail`, `done`.

Placeholder map (service stubs in `niue-payments/niue-makoto/services`):

| placeholder | replacement |
| --- | --- |
| core `pending_kasumi` (state reads/writes behind the user routes) | `kc_state::read_snapshot`, `query`, `admit_capacity`, `mutate`, `lookup_receipt` |
| core `pending_kasumi_ping` | a `kc_rpc` call with a short deadline whose `ok` is the component's health (the Rust `audit::native::ping` call itself is not ported here) |
| fi_core `pending_kasumi_client`, fi_bank `pending_kasumi(collection, id)` | `kc_rpc::get` / `kc_rpc::read_snapshot` and `kc_state::mutate` (fi-core uses niue-core's `KasumiState`) |
| kyc_vault `pending_kasumi_proto` | `kc_rpc` reads with a 5 s deadline, `kc_rpc::other` for staged calls, `kc_state::mutate_conditional` |
| operator_gateway `pending_kasumi_connect` | `kc_rpc::connect` (one pin, the profile's CA, identity and bearer) |
| operator_gateway `pending_kasumi_read`, `pending_kasumi_probe` | `kc_rpc::read_snapshot` with a 5 s deadline and `max_json` 1 MiB; the exact-document checks stay in the gateway |
| operator_gateway `pending_kasumi_mutate` | `kc_rpc::mutate` with a 5 s deadline, no retry |
| operator_gateway `pending_kasumi_load_profile`, `pending_kasumi_require_binding` | **not provided**: `ClientProfile` loading (`kasumi-client/src/profile.rs`) is unfinished, see below |

The caller supplies what the Rust client computes from typed values: the batch's
canonical digest (`MutationBatch::digest`), its distinct targets (`push_target`, sorted
ascending, newline-separated) and the receipt scope.

## The three commands (from `libraries/kasumi_client`)

```
K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu
export XDG_CACHE_HOME=$PWD/target/xdg-cache

# check
$K --package . check
# native tests (tokio's clock examples need the world file)
$K --package . test --native --world ../tonic/conformance/world.json
# conformance: builds conformance/client, makes a throwaway PKI under target/conf-pki
# with ../tonic/conformance/make_certs.sh, runs every case against the Kasumi-shaped
# conformance/server.js, the 20 s mutation-deadline case and a 100,000-call leak run,
# deletes the PKI. Needs /opt/homebrew/bin/node, python3.12, openssl; loopback only.
sh conformance/run.sh --slow --leak 100000
```

## Status (2026-12-19)

| What | Result | Log |
| --- | --- | --- |
| check | passed: 11288 obligations accepted, 902 functions, 107 spec functions, 40 lemmas, 803 examples, 12 s warm | `target/check5.log` |
| native tests | passed: interpreter 821 of 821; native 701 agree, 0 disagree, 120 not run natively; exit 0 | `target/test2.log` |
| conformance | 95 passed, 0 failed (with `--slow --leak 100000`) | `target/conf6.log` |

Leak run (`target/conf6.log`): 100,000 calls cycling snapshot, query, get, mutate,
receipt, admission, a refused receipt and a gRPC error, all answered as expected in
31.1 s; driver RSS 8,224-8,240 KiB, 12 descriptors (2 TCP) throughout. Earlier runs
on the loaded Mac (`conf3.log`-`conf5.log`) took 123-145 s and showed the second
worker of a pool opening its connection late (12 to 14 descriptors) and the OS
reclaiming pages (8,304 to 5,728 KiB); the checks now bound TCP sockets to the 4
workers, require the other descriptors to be constant and RSS not to grow.
`conf5.log` failed one case on the deadline race now accepted (a retry started just
before the 5 s deadline ends with DEADLINE_EXCEEDED instead of the last refusal).

## Conformance (`conformance/`)

`server.js` answers like KasumiData (Node `http2`, protobuf and gRPC frames written
by hand, TLS 1.3 with a client certificate required, the bearer token checked on
every call; the request's first field picks the case). `client/` is a Kamotsu binary
that calls `kc_rpc` and `kc_state` from standard input; `run.py` holds the cases.

Cases: snapshot envelope (ok, missing, length not matching the rest, reply over the
limit), Kasumi codes from `grpc-status-details-bin` (UNAVAILABLE, INDEX_REQUIRED,
RESOURCE_EXHAUSTED, NOT_FOUND), niue-core read retries (two capacity refusals then
ok, audit capacity, no retry on other codes, capacity until the 5 s deadline with
paced pauses, gRPC 8 without a Kasumi code, oversized reply retried), query checks
(rows over limit, row newer than the revision, rows with aggregates, row without
id, aggregates with cursor, unknown field), get (document, absent, other id,
version 0, NOT_FOUND), write receipt checks (contract, revision 0, unsorted,
extra, missing, entry revision, bad path, escaped paths, local target checks),
niue-core mutation (capacity resend, failure settled by receipt: committed,
none, CONFLICT, SEALED, bad receipt), kyc-vault conditional mutation, receipt
checks (code, scope, digest, digest without outcome, targets), capacity admission
(each field check, unknown field, duplicate member, over 4096, capacity retry),
staged begin/append, staged status, change feed, close lease, collections, an
unimplemented RPC, connect without a trust list, `grpc-timeout` on receipt
lookups, how many times each case was sent.

## Retry rules ported (niue-core/src/kasumi_state.rs, kyc-vault/src/kasumi_native.rs)

- Deadlines: reads, receipt lookups and capacity admission 5 s; mutation 20 s;
  receipt probe every 5 s while a mutation is refused for capacity.
- Capacity (`is_capacity`): gRPC 8 with Kasumi RESOURCE_EXHAUSTED; for bounded reads
  (snapshot, query) also gRPC 8 without a Kasumi code (the Rust `DecodeRejected`
  form, which includes the envelope's over-limit length). Audit capacity: Kasumi
  AUDIT_UNAVAILABLE with gRPC 14.
- Pauses: 10, 25, 50, then 100 ms, each plus `random mod base` (Rust: `base * U[0,1)`);
  a pause that would reach the deadline ends the loop with the last refusal.
- Mutation: only a capacity refusal is offered again; anything else (or the
  deadline) is ambiguous and settled by one receipt lookup within 5 s: committed,
  CONFLICT (`A_CONFLICT`), other rejection (`A_REJECTED`), or `A_UNKNOWN`. A call
  never sent (pool full or queued past the deadline) is `A_BUSY`.
- Bounded reads (snapshot, query, get, collections, change feed and snapshot
  pages) report a reply over their byte limit, or a snapshot envelope whose length
  is over `max_json` or does not match the rest, as gRPC 8 without a Kasumi code
  (`A_INVALID`), as `snapshot_decode::transport` does; niue-core retries these as
  capacity until the deadline.
- niue-core's FIFO limit of 24 in-flight RPCs is the pools' bounded queue: a call
  that waits past its deadline is `A_BUSY` with nothing sent; a full queue (64 per
  pool) is `A_BUSY` at once (the Rust semaphore would wait until the deadline).

## Differences and unfinished work

1. JSON semantic checks of snapshot replies (`snapshot_decode/semantic.rs`,
   `resources.rs`, token budgets), of staged status (`staged_status::decode`) and
   of collection definitions are not done: the JSON is returned for the caller.
2. Query: duplicate row ids, the revision of later pages and the token budget are
   not checked.
3. Kasumi metadata limit: the h2 engine caps response header lists at 16 KiB
   (the Rust client allows 64 KiB).
4. `connect` takes PEM; the Rust transport also requires the origin to be https and
   pins to be non-empty: pass a non-empty `pins` to match it.
5. A bounded read whose request is over the encoding limit is refused locally
   (`A_LOCAL`, gRPC 11) and not retried; the Rust read path normalizes it to
   ResourceExhausted, which niue-core would retry until its deadline.
6. Compressed or second messages in a bounded read are Internal (tonic's answer);
   the Rust read path reports DataLoss. Neither is retried in either.
7. The services' call sites (`pending_kasumi*`) are not switched over: that is the
   service lanes' work.
8. `ClientProfile` (`profile.rs`: format-2 JSON with `deny_unknown_fields`, UUID family
   and incarnation, https origins, absolute paths, `sha256:` pins, administrative
   members, the SHA-256 of the exact file bytes, `require_database_binding`, the
   bearer reloaded from its file per call) is not ported. It reads owner-only files
   (`read_file(path, max, true)` checks the inode's owner, mode and link count), which
   needs the host file-metadata call other lanes list as `pending_host_fs_metadata`.
