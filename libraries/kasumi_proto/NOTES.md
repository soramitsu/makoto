# kasumi_proto: Kasumi wire messages for Makoto

## Renames and signature changes

- 2026-12-19: the contracts name `prost_utf8::utf8_span` (prost's copy of std's definition)
  instead of `std::string::utf8_span`; kasumi_proto no longer imports std's `string`
  module, which made every 0.2 package without an `alloc` grant in the same graph fail with
  E0701 (see prost's NOTES). No signature changed.

New library (plain directory, untracked). Depends on `prost` (path `../prost`).
Schema: `/Users/takemiyamakoto/soramitsudev/kasumi/crates/kasumi-client/proto/kasumi.proto`
(package `kasumi.v1`), read-only. Behaviour follows the Rust client in
`kasumi/crates/kasumi-client/src` and tonic 0.14.6.

## Status

Toolchain: `K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu`.

All results below are for the files as they are now (18 December 2026), with no
other file open in an editor. The `check` re-proves the `prost` dependency as well.

| Check | Command (from `libraries/kasumi_proto`) | Result |
| --- | --- | --- |
| Proofs | `$K --package . check` | passed: 2462 obligations accepted (makoto-linear/4); 109 functions, 47 spec functions, 40 lemmas, 240 examples (`target/check7.log`, 27 s with a warm cache) |
| Tests | `$K --package . test --native` | 241 of 241 tests and examples passed in the interpreter; 241 agree natively, 0 disagree (`target/test1.log`) |
| Conformance, full | `python3.12 -B conformance/compare.py --kamotsu $K` | PASS, 0 failures, 18 625 cases (`target/conf_full2.log`, 379 s) |
| Conformance, quick | `python3.12 -B conformance/compare.py --kamotsu $K --quick` | PASS, 0 failures, 4 435 cases (`target/conf_quick.log`) |

## Modules

### `kasumi_proto` (messages)

Request encoders, each as a size function, a writer into a caller buffer and a `Vec`
appender (the vector is unchanged on allocation failure; the appender's bytes are the
writer's, compared by the conformance harness, not by a proof):

| Function | Messages |
|---|---|
| `bytes_request_len`, `put_bytes_request`, `push_bytes_request` | every `{ bytes x = 1; }` request (ReadSnapshotRequest, QueryRequest, MutateRequest, MutationCapacityRequest, Begin/Append/StopStagedTransactionRequest, StagedTransactionReference, OpenSnapshotLeaseRequest, ReadSnapshotPageRequest, ScanSnapshotPageRequest, ReadRestoreLineageRequest, ReadChangeFeedRequest and the admin/authority JSON requests) and the one-string requests `ReceiptRequest`, `SnapshotLeaseReference`, `ControlIntentReference` |
| `string_pair_len`, `put_string_pair`, `push_string_pair` | `GetRequest`, `AuthorityReceiptRequest`, `ControlChangeReference` |
| `put_bool_request` | `SetSuspendedRequest` |
| (nothing to write) | `CollectionsRequest` (empty) |

proto3 leaves out empty fields, and so do these encoders, so the bytes equal
`prost::Message::encode`. String arguments are byte slices; the server refuses
non-UTF-8 strings.

Span-based response readers. Each takes `buf[start..end)` and `strict`, returns a
view of presence flags, integers and `Span`s, and proves that every span lies inside
`[start, end)` and every `string` span is UTF-8 (`prost_utf8::utf8_span`):

| Reader | Messages |
|---|---|
| `decode_bytes_message` | every `{ bytes x = 1; }` response: ReadSnapshotResponse, ReadRestoreLineageResponse, ReadChangeFeedResponse, StagedTransactionStatusResponse, SnapshotLeaseResponse, SnapshotScanPageResponse, MutationCapacityResponse, ... |
| `decode_json_envelope` | the strict snapshot envelope of `snapshot_decode/transport.rs::envelope` (ReadSnapshot, OpenSnapshotLease, ReadSnapshotPage, ScanSnapshotPage, ReadChangeFeed): byte 10, a canonical length `<= max`, then exactly that many bytes to the end |
| `decode_get_response`, `decode_document` | GetResponse, Document |
| `decode_query_response`, `decode_query_row` | QueryResponse (rows and aggregates checked and counted), QueryRow (score as IEEE bits) |
| `decode_write_receipt`, `decode_version_entry` | WriteReceipt (Mutate and staged calls), VersionEntry |
| `decode_receipt_response`, `decode_database_error`, `decode_scope` | ReceiptResponse, DatabaseError, MutationReceiptScope. `decode_receipt_response` validates the nested messages and returns `outcome` (0 none, 1 committed, 2 rejected), the span of the oneof member's payload (`outcome_span`), `request_digest` and the scope's span (`has_scope`, `scope_span`); read the nested views again with `decode_write_receipt`, `decode_database_error` and `decode_scope` on those spans |
| `decode_repeated_bytes` | CollectionsResponse |
| `decode_empty` | CloseSnapshotLeaseResponse, CollectionsRequest |

Repeated entries are counted and fully checked; walk them afterwards with
`prost::seek_field` and the field-number constants (`QUERY_RESPONSE_ROWS`, ...).
JSON payloads are opaque spans and are not parsed.

Modes. `strict == false` is the Rust `prost` decoder: unknown fields skipped, the
last occurrence of a singular scalar/string/bytes field wins, a declared field with
the wrong wire type is refused. `strict == true` is the structural part of the Kasumi
literal traversal (`literal_decode/wire.rs`, used for Get, Query and Collections):
canonical varints, no unknown fields, no second occurrence of a singular field.
The Rust client decodes WriteReceipt, ReceiptResponse, MutationCapacityResponse,
StagedTransactionStatusResponse, ReadRestoreLineageResponse and
CloseSnapshotLeaseResponse with plain prost: use `strict == false` there.

Deliberate differences from prost, in both modes:

* A singular embedded message (`GetResponse.document`, `QueryRow.document`,
  `ReceiptResponse.scope`) or a `oneof` member that occurs twice is refused
  (`Duplicate`). prost merges a repeated singular message and replaces a oneof.
  Kasumi never sends either; the literal traversal refuses both too.
* Groups (wire types 3 and 4) are refused. prost skips them.

### `kasumi_grpc` (around the messages)

* `PATH_*`: the 18 `:path` values of `service KasumiData`.
* `CONTENT_TYPE`, `TE_TRAILERS`, `BEARER_PREFIX`, `MAX_BEARER_TOKEN` (32768),
  `MAX_METADATA` (64 KiB), `MAX_ENCODED_MESSAGE` (8 MiB + 64 KiB),
  `MAX_DECODED_MESSAGE` (16 MiB), from `lib.rs:465-466` and `lib.rs:852-853`.
* Frames: `put_frame_header`, `push_frame_header`, `read_frame`, `read_unary`.
  Compression flag 1 is `Compressed` and any other non-zero flag `InvalidFlag`
  (the client negotiates no compression); a length above the caller's max is
  `TooLarge` before the body is awaited, as in tonic's decoder; a unary body must be
  exactly one frame (`Trailing`, `Empty`).
* `GrpcCode` (17 codes), `code_from_u32`, `code_value`, `parse_grpc_status`
  (tonic `Code::from_bytes`: exactly `0`-`9` or `10`-`16`, else Unknown),
  `code_from_http_status` (tonic's fallback when `grpc-status` is missing:
  400 Internal, 401 Unauthenticated, 403 PermissionDenied, 404 Unimplemented,
  429/502/503/504 Unavailable, anything else, 200 included, Unknown).
* `grpc_timeout(nanos)`: tonic's `duration_to_grpc_timeout`, the most precise of
  n, u, m, S, M, H whose value has at most eight digits. Returns value and unit;
  write the value with a proven decimal writer (for example
  `h1_writer::write_decimal` in `libraries/http1`) followed by the unit byte.
* `bearer_token_ok`: `lib.rs:900-905` (`authorized`): 1 to 32768 bytes, all
  visible ASCII. The header value is `Bearer <token>` and the client marks it
  sensitive (HPACK never-indexed).

## Kasumi RPCs used by each Niue service

No service uses `KasumiAdmin`, the authority, pool or recovery APIs; all go through
the low-level `kasumi_client::KasumiClient`. Line numbers are in
`/Users/takemiyamakoto/soramitsudev/niue-payments` as of 2026-12-18.

| Service | RPC | Call sites |
|---|---|---|
| niue-core | ReadSnapshot | `niue-core/src/kasumi_state.rs:592` (point reads and snapshots via `KasumiState`, 5 s deadline) |
| niue-core | Query | `niue-core/src/kasumi_state.rs:676` (limit 1..=501, manual cursor paging) |
| niue-core | AdmitMutationCapacity | `niue-core/src/kasumi_state.rs:739` |
| niue-core | Mutate | `niue-core/src/kasumi_state.rs:776` (20 s `timeout_at`; resent only after ResourceExhausted) |
| niue-core | Receipt | `niue-core/src/kasumi_state.rs:794`, `:840` (`lookup_receipt`, `resolve_mutation`) |
| operator-gateway | ReadSnapshot | `niue-core/operator-gateway/src/otp_store.rs:331` |
| operator-gateway | Mutate | `niue-core/operator-gateway/src/otp_store.rs:339` (5 s timeout; no receipt lookup) |
| niue-fi-core/backend | ReadSnapshot, Query, AdmitMutationCapacity, Mutate, Receipt | through niue-core's `KasumiState` (`main.rs:7628`) |
| niue-fi-core/backend | ReadSnapshot, Mutate, Receipt | `src/kasumi_device_replay.rs:322`, `:358` (no timeout), `:366` (`resolve_mutation`); `src/bin/fi_offline_operator.rs:533`, `:644`, `:662` |
| kyc-vault | ReadSnapshot | `niue-fi-core/kyc-vault/src/kasumi_native.rs:202` |
| kyc-vault | Query | `niue-fi-core/kyc-vault/src/kasumi_native.rs:230` |
| kyc-vault | Mutate, Receipt | `niue-fi-core/kyc-vault/src/kasumi_native.rs:257` (no timeout), `:262` |
| kyc-vault | BeginStagedTransaction, AppendStagedChunk, FinalizeStagedTransaction, StagedTransactionStatus | `niue-fi-core/kyc-vault/src/kasumi_staged.rs:73`, `:83`, `:93`, `:106` (no deadlines) |

KasumiData RPCs no Niue service calls: Get, Collections, ReadRestoreLineage,
ReadChangeFeed, StopStagedTransaction, OpenSnapshotLease, ReadSnapshotPage,
ScanSnapshotPage, CloseSnapshotLease. They are implemented anyway.

Observations for the client lane: Mutate, AdmitMutationCapacity and the staged calls
are sent without `grpc-timeout` in several places; uncertain-outcome handling differs
between services (receipt lookup in niue-core and kyc-vault, none in the gateway).

## Work for the client lane: checks beyond decoding

The Rust client validates responses after decoding. These are not in this library
(they need JSON parsing, the request, limits or the original batch):

1. Write receipts (`kasumi-client/src/mutation_receipt.rs:45-80`,
   `decode_write_receipt`): `contract == WRITE_RECEIPT_CONTRACT`
   (`kasumi.write-receipt.v1`), `revision != 0`, every `target_path` canonical
   (`/<collection>/<id>` with `~` as `~0` and `/` as `~1`, `:6-40`) and strictly
   ascending, every entry's revision equal to the receipt revision, no duplicates.
2. Committed receipts against the batch (`mutation_receipt.rs:88-118`,
   `verify_committed_write_receipt`): exactly the batch's targets.
3. `ReceiptResponse` (`mutation_receipt.rs:130-`, `verify_mutation_receipt`): no
   outcome means empty digest and no scope; with an outcome, scope equal to the
   expected scope and `request_digest` equal to the batch digest; a rejected code
   parsed as a Kasumi `ErrorCode`.
4. Get (`literal_decode/wire.rs:157-188`): document id non-empty, at most
   `max_string_bytes`, equal to the requested id; version non-zero; body present;
   JSON token budget (`snapshot_decode/tokens.rs`).
5. Query (`literal_decode/wire.rs:189-300`, `row` at `:76-100`): rows only for a
   row query and at most the result limit; aggregates only for an aggregate query;
   score finite; document present with non-empty id and non-zero version; cursor
   absent for aggregates; revision equal to the first page's on later pages; every
   row's version at most the revision; unique ids; token budget.
6. Collections (`literal_decode/wire.rs:133-155`): at most `max_rows` definitions,
   each a valid collection definition JSON.
7. AdmitMutationCapacity (`lib.rs:589-630`): decode limit 8192 bytes, JSON at most
   4096 bytes, tenant and incarnation equal to the request, policy and schema epochs
   non-zero, input digest equal to the batch digest.
8. Snapshot family (`snapshot_decode/mod.rs`, `semantic.rs`, `resources.rs`): the
   envelope (done here), then JSON limits and semantic checks per request kind.
9. Transport (`snapshot_decode/transport.rs`, `lib.rs:880-920`): single message, no
   trailing bytes, metadata at most 64 KiB, the deadline converted to
   `grpc-timeout` and an elapsed deadline refused locally as DeadlineExceeded, the
   database error code carried as JSON `{"code","message"}` in base64
   `grpc-status-details-bin`, `grpc-message` percent-decoded.

Error mapping of the envelope: the Rust client reports a missing tag or a bad length
varint as `data_loss` and a length over the maximum or not equal to the remaining
bytes as `resource_exhausted`; here those are `Missing`/`Truncated`/`NonCanonical`/
`VarintOverflow` and `Limit`/`LengthOverrun`.

## Conformance

`conformance/` is a Kamotsu binary (`src/main.mkt`) that runs every reader,
encoder and gRPC helper on records from standard input, `kref.py` (a reference
decoder over `../prost/conformance/pbref.py`, standard library only) and
`compare.py`. See the status table for the run.

What it covers, against the real `kasumi.proto`:

1. protoc to Makoto: random values for every response message (and their nested
   messages) are written in text format, encoded by `protoc --encode`, and decoded
   by the driver in both modes; the views must match the values. The six other
   bytes-only responses are decoded the same way.
2. Malformed and unknown input: random raw messages with unknown field numbers
   (from 5 up to 2^29 - 1, all four wire types), wrong wire types on declared
   fields, padded varints, repeated singular fields and nested messages three deep,
   plus a mutation of each (a replaced or bit-flipped byte, a truncation or an
   inserted byte), are decoded by the
   driver and by `kref.py` in both modes and must agree exactly, error kind
   included. `protoc --decode` is the acceptance oracle for prost mode.
3. Makoto to protoc: every request encoder's output (size function, writer and
   appender compared byte for byte) is decoded by `protoc --decode` into the 13
   bytes requests, the one-string requests `ReceiptRequest` and
   `SnapshotLeaseReference`, the three string-pair requests and
   `SetSuspendedRequest`, and must give back the inputs.
4. gRPC pieces against Python transcriptions of the Rust client and tonic: the
   snapshot envelope, frames and unary bodies, frame headers, `grpc-status`, the
   HTTP fallback, `grpc-timeout`, bearer tokens, `code_from_u32`.

Full run (`target/conf_full2.log`), grouped:

| Comparison | Comparisons | Cases | Mismatches |
| --- | ---: | ---: | ---: |
| protoc --encode values (12 messages) | 12 | 576 | 0 |
| decode protoc-encoded (18 messages) | 18 | 1344 | 0 |
| fuzz, both modes (12 messages) | 12 | 7680 | 0 |
| protoc --decode acceptance (12 messages) | 12 | 3840 | 0 |
| encoders through protoc --decode | 1 | 306 | 0 |
| json envelope | 1 | 606 | 0 |
| frame | 1 | 603 | 0 |
| unary frame | 1 | 603 | 0 |
| frame header | 1 | 58 | 0 |
| grpc-status | 1 | 831 | 0 |
| http status fallback | 1 | 116 | 0 |
| grpc-timeout | 1 | 1213 | 0 |
| bearer token | 1 | 808 | 0 |
| code_from_u32 | 1 | 41 | 0 |

Documented differences from C++ protobuf seen by the acceptance oracle in that run
(each is prost's behaviour; none is a mismatch with prost):

* 241 `WireType`: a declared field with the wrong wire type. prost refuses it; C++
  keeps it as an unknown field.
* 97 `Duplicate`: a second singular message or oneof member. This library refuses
  it (as the literal traversal does); prost and C++ merge or replace.
* 229 inputs C++ refuses but prost accepts: a key or length prefix padded beyond
  five bytes (C++ reads them as 32-bit varints).
* 2 `InvalidKey`: a five-byte key above `u32::MAX`; C++ drops the high bits, prost
  refuses.
* 2 `VarintOverflow`: a tenth varint byte above 1; C++ truncates, prost refuses.

The first full run failed on the two `InvalidKey` cases and the first quick run on
28 five-byte-prefix cases, before those two C++ behaviours were understood and
classified (confirmed with `protoc --decode_raw`, see `../prost/NOTES.md`); no
decoder changed.

## Checker notes

### What is proved

* Every decoder reads only inside `buf[start..end)`, and every span it returns lies
  inside `[start, end)` (`within`); every `string` span is UTF-8
  (`prost_utf8::utf8_span`, `text_in`). Nested views (`GetResponse.document`,
  `QueryRow.document`) are widened from the nested message's bounds to the outer
  ones by the lemmas `text_widen` and `document_widen`.
* Request writers: `result == at + *_len` (the exact proto3 size, empty fields left
  out) and only `out[at, result)` changes (`wrote`, chained with `wrote_trans`).
  The bytes themselves are not stated in these contracts; they are written by
  `prost::put_len_field` and checked by the examples and by `protoc --decode`.
* `put_frame_header`: the flag byte is 0 and the next four bytes are `len`
  big-endian (`be32`). `read_frame` and `read_unary`: the flag is 0, the message
  span starts at `start + 5`, its length is the big-endian header value, at most
  `max` and inside the input; `read_unary` also ends exactly at `end`.
* `bearer_token_ok` returns true exactly when the token is 1 to 32768 bytes of
  visible ASCII (`token_ok`, stated as two implications).
* `code_from_u32(n)` has value `n` for `n <= 16` and is Unknown (2) above;
  `code_value` is the code's number; `parse_grpc_status` equals the spec
  `status_digits` (tonic's `Code::from_bytes`), `code_from_http_status` the spec
  `http_code`, and `grpc_timeout` the specs `timeout_unit`/`timeout_value` with at
  most eight digits.

### Contracts dropped or changed to get a complete proof

* `push_bytes_request`, `push_string_pair`, `push_frame_header`: only "a failure
  leaves `v` unchanged" is proved. The clauses "the vector grew by the size
  function" and "the old bytes are a prefix and the new bytes are what `put_*`
  writes" were dropped, for the same checker limit as in `prost` (a vector's length
  and contents after an extend are an "unsupported record or enum expression").
  The conformance harness compares each appender with its writer byte for byte.
* `ReceiptResponseView` no longer embeds the nested `WriteReceiptView`,
  `DatabaseErrorView` and `ScopeView`: a postcondition over a record of about 28
  leaf fields hit "unsupported record or enum expression". It now carries the
  nested spans, and the nested messages are validated (and can be read again) with
  their own decoders.
* `read_frame` and `read_unary` share a private `frame_len` that returns the length
  through a `&mut usize`: returning it inside `Result<usize, _>` and re-wrapping it
  lost the facts about the value (the `r?` limit noted in `../prost/NOTES.md`).
* `token_ok` is defined with a bounded recursive predicate `visible(s, i, e)`
  instead of a `forall`: the prover omitted the nested-quantifier premise at the
  loop's early return. A recursive measure over `s.len() - i` alone was refused
  ("unsupported recursive measure"); `e - i` with an explicit end is accepted.
* `put_frame_header` computes the bytes by successive `/ 256` and `% 256` steps and
  proves `be32` with the unfolding lemma `be32_of`: asserting the big-endian sum
  directly from `len / 16777216` etc. was refused ("Euclidean division
  traversal").
* Decoders read fields through a private `next_field` that states only the span
  facts (`old(pos) < start <= end == pos`), so a decoder's proof context does not
  carry `field_in` (inlining it multiplied branches past the prover's limit). To let
  `next_field` prove them, they were added as separate `ensures` clauses of
  `prost::read_field` (claims copied out of `field_in` hit "unsupported record or
  enum expression").

### Checker limits met

The same as in `../prost/NOTES.md` (E0655, E0601, E0117, E0121, E0503, E0212, vector
contents, `r?` re-wrapping, branch and premise limits, Euclidean division across
steps), plus: a recursive spec function needs a measure of the form `bound - i`
with both terms parameters; a nested quantifier inside a spec function used as a
premise can be dropped by premise selection.
