# kasumi_client: the typed Kasumi client for the Niue services (Makoto 0.2)

New library (plain directory, untracked), lane `tonic` + `kasumi_client`, started
2026-12-19. Depends on `aa_kc_pad` (layout padding, see below), `tonic` (gRPC over `h2`
and `tokio` TLS), `kasumi_proto` (wire messages), `serde_json` (reader), `prost`,
`tokio`, `h2`, `sha2`, and since the second landing `url`, `uuid`, `hex`.
Capabilities: `io alloc net time thread rand` (a dependent must grant them; unchanged
by the second landing). The profile's file reads are a package of their own, `files/`
(`kasumi_client_files`, module `kc_files`), because they need `fs` as well.

## State (2026-12-23, night)

Landed over the live library together with `tonic` by the coordinating session; the time and
the in-place runs are in "Status". Before the landing every step of `target/lane` had ended
with exit 0 (`target/lane/logs/summary.log`): both libraries' checks and tests, the two
100,000-call runs, and `check` of five consumer roots against the staged copy.

What a consumer must do is in the next table. Known: `fi_store/shell/conformance/client`
gives the two new `Profile` fields and links the live library; `kyc_vault/server` must grant
`fs`; `fi_cases/conformance/live/driver` must pass the server's pin.

## Renames and signature changes

Second landing, staged 2026-12-19 to 2026-12-23 in `target/dev`, landed together with
`tonic`. Everything below is in effect from the moment the files moved.

| change | effect on a caller | what to do |
| --- | --- | --- |
| `kc_rpc::connect` refuses an empty `pins` (Rust `peer certificate pins missing`) | **fi_cases' live driver** (`conformance/live/driver/src/main.mkt:351`, empty pins and `server_name` `localhost`) gets `None` | pass the server's 32-byte SHA-256 leaf pin(s) |
| `kc_rpc::connect` refuses `server_name != host`, an upper-case host, an `authority` other than `host[:port]` (port omitted when 443, IPv6 host in brackets), port 0, a host over 253 bytes | a caller that addressed `127.0.0.1` with `server_name` `localhost` gets `None` | pass the same text for both (an IP literal is checked against the certificate's IP SAN, as rustls does); `kc_rpc::origin_ok(host, port, server_name, authority)` answers the same question without connecting |
| `kc_rpc::connect` refuses an empty certificate chain or key (the Rust always presents a client identity) and pins not a multiple of 32 bytes | `None` | pass both PEMs |
| new `kc_rpc::origin_ok` | none | |
| `kc_check::is_capacity(a, true)` also accepts `A_LOCAL` gRPC 8 | a read whose request is over its encoding limit is now asked again until the deadline, as niue-core does | nothing, if you use `kc_state` |
| a bounded read (`read_snapshot`, `query`, `get`, `other`) whose request is over the encoding limit is `A_LOCAL` gRPC 8 ResourceExhausted (was gRPC 11), not sent | Rust: `snapshot_decode/mod.rs:70` `result.map_err(\|_\| exhausted())`, `resources.rs:266`; niue-core `is_capacity` (`kasumi_state.rs:295`) retries it | match on gRPC 8, not 11 |
| a compressed or second response message in a bounded read is `A_INVALID` gRPC 15 DataLoss (was 13 Internal) | Rust: `snapshot_decode/transport.rs:79` (second message), `:169` (extra bytes), `:182` (compressed) | match on 15 |
| a call that finds its pool full waits for room until its deadline (was `A_BUSY` at once) | no `A_BUSY` gRPC 8 any more; a wait past the deadline is `A_BUSY` gRPC 4, nothing sent (niue-core's `rpc_slot` gives `Busy`, `kasumi_state.rs:707-712`) | nothing |
| new module `kc_snapshot` (point reads: `point_limits`, `limits_ok`, `admit`, `point_request`, `point_reply`, `point_read_set`; structs `Limits`, `Point`) | none | |
| new `kc_state::point` | none | see "For services" |
| new module `kc_profile` (`Profile`, `load`, `require_binding`, `connect_with_unchecked_material`) | none; bytes only, no new capability | see "For services" |
| `kc_profile::Profile` has `native_endpoint` and `mcp_endpoint` (added 2026-12-23 for kyc_vault, before the landing) | none for a caller of `load`; code that writes a `Profile` literal must give both (`fi_store/shell/conformance/client/src/main.mkt:391` is the only one) | any text, e.g. the URL the driver connects to |
| new package `kasumi_client/files` (`kasumi_client_files`), module `kc_files`: `read_file`, `load_file`, `bearer`, `connect`, `fresh`, `FileError` | grants `fs`; nothing for a consumer that does not link it | only the binary that starts a service links it, and grants `fs` |
| new `kc_rpc::with_token`, `kc_rpc::wipe_token` | none | the Rust services read the bearer file for each operation: see "For services", 4 |
| new dependencies `url`, `uuid`, `hex`, and `aa_kc_pad` listed **first** | every consumer now links them; `aa_kc_pad` adds 129 fieldless enums early in a consumer's type numbering, which moves Core type 128 (`mk_s128`, AGENTS.md) | a consumer with its own `aa_*_pad` first is unaffected; otherwise re-run your native build |
| `tonic`: `tn_call::Outcome` has a new field `framing: u8` | only code that writes an `Outcome` literal (none of the consumers found) | add `framing: 0` |
| `h2`'s module `frame` is `h2_frame` (h2's owner, already live; `flow`, `huffman`, `hpack`, `conn` keep their names) | kasumi_client can be linked with norito and every Iroha library | nothing |

Probes run before landing: kasumi_client with chrono and fi_models
(`target/dev/probe_fi`); kasumi_client in one program with four packages that grant
no capability (pem, data_encoding, ipaddr, language_tags; with url, uuid, hex and zeroize
that makes eight; `target/dev/probe_noalloc`); kasumi_client with norito
(`target/dev/probe_norito_before`, h2 as it was: K0003; `probe_norito_after`, the
renamed module: checks). Results in "Status".

## For services

**A service loads its Kasumi profile from files with `kc_files`, on the frozen compiler.**
(Earlier versions of these notes said that this had to wait for `os_file_stat`. That was
wrong: `os_open` mode 4 of the frozen runtime makes the Rust's owner-only check. See "The
file checks".)

**`kc_files` needs `fs`, and a root must grant every capability any linked package uses,
called or not (E0701).** So a library never links it. Only the binary that starts a service
does, reads the profile, connects, and hands the `Client` and `Profile` to the service's
libraries. The binaries that will link it, and whether their manifest grants `fs` today:

| binary (under `niue-payments/niue-makoto/services`) | `fs` on 2026-12-23 |
| --- | --- |
| `core` (`niue_core`) | granted |
| `fi_core` (`niue_fi_core`) | granted |
| `operator_gateway/server` (`niue_operator_gateway_server`) | granted |
| `kyc_vault/server` (`niue_kyc_vault_server`) | **not granted: add `fs = true`** |

Conformance drivers that start a service from files need it too. No other consumer changes
its capabilities.

Exact calls (`kc_rpc` and `kc_state` calls use `io alloc net time thread rand` at most;
`kc_files` adds `fs`). Deadlines are absolute steady-clock milliseconds from tokio:

```
let mut clk: deadline::Clock = deadline::clock();
let t: u64 = clk.now();
let d5: u64 = deadline::after(t, 5000);
```

1. **Load a profile from a path**: `kc_files::load_file(&path) -> Result<kc_profile::Profile, kc_files::FileError>`;
   the error's `code`, `file` and `errno` say what was refused, for the start-up refusal.
   On bytes already in hand (tests, drivers): `kc_profile::load(&bytes)` is
   `ClientProfile::load_with_sha256` after the read (format 2, `deny_unknown_fields`, UUID
   family and incarnation, https origins, absolute paths, 64-digit hex pins, administrative
   members; `p.sha256` the lower-case hex SHA-256 of the exact bytes).
   **The deployment's endpoint rule** comes between the digest comparison and the binding:
   compare `p.native_endpoint` and `p.mcp_endpoint` with the exact texts the deployment
   allots. They are the profile's own texts, byte for byte (the decoded JSON string, as the
   Rust `String`; not the URL parser's serialization, so `https://127.0.0.1:19130/` is not
   `https://127.0.0.1:19130`). Under `taira-universal` both services demand
   `https://127.0.0.1:19130` and `https://127.0.0.1:19132/mcp`: the vault in
   `kasumi_native.rs:101` (`validate_kasumi_endpoints`, `deployment_profile.rs:60`), FI Core
   in `kasumi_device_replay.rs:144` (`validate_public_kasumi_profile`,
   `deployment_profile.rs:130`). FI Core's rule also checks the profile's own path before the
   load (`:135`) and the four paths in the profile (`p.server_ca`, `p.certificate`,
   `p.private_key`, `p.bearer_file`): each inside `/etc/niue/kasumi/profiles`, and equal to
   its `canonicalize`d form (no component a symbolic link). The first half is text. The
   frozen host has no call that resolves a path, but `os_open` mode 2 opens a directory with
   `O_NOFOLLOW` (`host_io.c:312`, `:318`), so opening every parent of the path in mode 2 and
   the file in mode 0 or 4 should refuse the same links; read from the source, not run, and
   not part of `kc_files`. niue-core and the gateway have no such rule.
2. **Require a binding**: `kc_profile::require_binding(&p, tenant, incarnation_text, principal, family_id_text) -> bool`
   (`require_database_binding`; UUID texts in any form `Uuid::parse_str` 1.26 accepts).
3. **Connect**: `kc_files::connect(&p, workers) -> Result<kc_rpc::Client, FileError>` reads
   the certificate, the owner-only key, the CA and the bearer from the profile's paths.
   For loopback tests and drivers only:
   `kc_profile::connect_with_unchecked_material(&p, roots_pem, cert_pem, key_pem, token, workers)`,
   which performs **no** file check at all (the caller vouches for the material), or
   directly `kc_rpc::connect(host, port, host, authority, roots_pem, cert_pem, key_pem, pins, token, workers)`
   with a **non-empty** pin list (32 bytes each), `server_name == host`, `authority`
   `host:port` (`host` alone for 443). The Rust connects eagerly (a wrong pin fails at
   start); this client connects on the first call, so a wrong pin shows as the first
   call failing in the handshake with nothing sent.
4. **The bearer is read for each operation**, as the Rust services do (`profile.bearer()`
   before each call: niue-core `kasumi_state.rs:474`, `:587`, `:671`, `:725`, `:764`;
   gateway `otp_store.rs:243`, `:323`, `:337`; vault `kasumi_native.rs:126`, `:192`,
   `:225`, `:255`): `kc_files::fresh(&c, &p) -> Result<Client, FileError>` gives a client
   over the same connections with the token the file holds now. Use it for the one
   operation and its retries, then `kc_rpc::wipe_token(&mut now)`. When the file is
   refused, refuse the operation. A library that has no `fs` takes the `&Client` it is to
   use as an argument.
5. **Read a snapshot (gateway: 5 s, 1 MiB, no retry)**:
   `kc_rpc::read_snapshot(&c, &request_json, 1048576, d5, &mut out)`; the JSON is
   `out[a.start..a.end]`. With niue-core's retry rule: `kc_state::read_snapshot(&c, &request_json, max_json, &mut out)`.
6. **Mutate (gateway: 5 s, no retry)**: `kc_rpc::mutate(&c, &batch_json, &targets, d5, &mut out)`;
   `targets` sorted, distinct, newline-separated (`kc_check::push_target`). With
   niue-core's resend-and-receipt rule: `kc_state::mutate(&c, &batch_json, &original, &mut out)`.
7. **Point** (niue-core `KasumiState::point`, `kasumi_state.rs` 575-617):
   `kc_state::point(&c, collection, id, kc_snapshot::POINT_BYTES, incarnation16, &mut out)`;
   `count` 1 with the version in `revision` and the body at `out[a.start..a.end]`, or
   `count` 0 (absent); then `kc_snapshot::point_read_set(collection, id, incarnation16, a.policy_epoch, a.schema_epoch, a.revision, &mut set)`
   for the batch's read set. Retries: capacity and audit capacity until 5 s.
8. **Audit readiness** (stays in the services, a composition of `point` and `query`):
   niue-core `audit/native.rs:26` reads `point(EVENTS_COLLECTION, "audit-readiness-probe")`,
   `point(IDEMPOTENCY_COLLECTION, "audit-readiness-probe")`, then
   `query(event_query("niue", empty_query(), i64::MIN, i64::MAX, None, 1))`; the FI backend
   (`audit/native.rs:130`) the same with key `"startup-probe"`.

The gateway's JSON forms (its NOTES "The Kasumi store calls"): its N-key
`SnapshotReadResponse` check (`gw_kasumi::decode_snapshot`) **stays in the gateway**:
`kc_snapshot` covers the one-key point read only, and the general N-key
`read_response` check is not ported yet (see "Differences", 1). `MutationBatch`
serialization and digest are the caller's; `kc_rpc::mutate` checks the committed
receipt against the sorted targets.

## The file checks (`kc_files`)

Rust: kasumi-client `profile.rs:242-279` `read_file` at `ec0e5db0` (the bearer file:
kasumi-transport `credentials.rs:43-76`, the same checks). Host: makoto d5d61bd
`crates/makoto-cgen/src/host_io.c`. The host lines are C code that was read and run, not
proved: the checker knows only that `os_open` returns a handle or a negative error.

| check | Rust | here | outcome here |
| --- | --- | --- | --- |
| absolute path | `:243` (`credentials.rs:33`) | `kc_files::read_file` | `NOT_ABSOLUTE` |
| the last component is not a symbolic link | `:249` `O_NOFOLLOW` | host `:312` `O_NOFOLLOW`, every mode | `OPEN_FAILED`, -ELOOP |
| a FIFO or device does not block the open; not inherited | `:249` `O_NONBLOCK`, `O_CLOEXEC` | host `:312` | |
| regular file, read from the descriptor | `:254-258` | host `:328-329` `fstat`, `S_ISREG` | `OPEN_FAILED`, -EINVAL |
| private: owner is the effective user, from the descriptor | `:263` | host `:330` `st_uid != geteuid()`, mode 4 | `OPEN_FAILED`, -EACCES |
| private: no group or other permission bit | `:263` `mode & 0o077 == 0` | host `:330` `st_mode & 0077`, mode 4 | `OPEN_FAILED`, -EACCES |
| not empty, at most the limit | `:267-270` | `kc_files::read_open`, from `os_file_snapshot` | `BYTE_LIMIT` |
| exactly the observed length, nothing after it | `:271` `read_observed` | `kc_files::fill` | `CHANGED` |
| size and modification time the same after the read | `:272-276` | `kc_files::unchanged`, a second `os_file_snapshot` | `CHANGED` |
| what was read is wiped on a refusal | `:277` (`Zeroizing`) | `zeroize::bytes` on each refusal after the read | |
| bearer: UTF-8, one final newline removed, 1 to 16384 visible ASCII | `credentials.rs:74`, `:97-110` | `kc_files::bearer` (visible ASCII is UTF-8) | `TOKEN_MALFORMED` |

What the Rust checks and the host does not: the absolute path, the size limit, the
emptiness and the change during the read. They are done in `kc_files`, above.

What **neither** side checks: the directories on the way (who owns them, who may write to
them, whether one is a symbolic link: `O_NOFOLLOW` is about the last component only), the
link count, access control lists.

**Differs from the Rust, or limits a user of mode 4 must know:**

- The text of the refusal: the Rust names the path; `FileError` gives a code, which file and
  the host's error number, never the path.
- A file the user may not open and a private file with loose permissions are both -EACCES.
- Mode 4 cannot tell exact permission bits apart: 0700 and 0500 pass, as in `profile.rs`. A
  service file whose Rust wants exact bits cannot be checked with it: FI Core
  `totp_crypto.rs:209` and `bin/bootstrap_identifier_policies.rs:91` (exactly 0400 or 0600),
  niue-core `native_browser_allocation.rs:84` (exactly 0400), vault `config.rs:369`. The
  frozen runtime gives a program no way to read the mode. The link count, which the FI
  tools also check (`nlink() == 1`), is word 2 of `os_file_snapshot`.

**Not verified:** nothing was run on Linux (macOS only; the same C source). A private file
of another owner whose bits are owner-only was not made (that needs root): root's
`/private/etc/hosts` is refused, but it is mode 0644, so the bits alone refuse it. The owner
half of host line 330 is read from source.

## Stricter than the Rust (list for the owner)

Each refusal the port makes that the Rust does not:

1. **URLs in a profile** (`kc_profile::load`): the `url` library's strict profile, not
   kc_profile, refuses inputs the WHATWG parser of the Rust `url` crate accepts: IDNA
   hosts (`xn--` and non-ASCII), IPv4 shorthand (`127.1`, `0x7f.1`), dot segments and
   `%2e`, `https:/host` and `https:host`, ports with leading zeros, a trailing-dot host,
   characters the parser would percent-encode (a space in a path) or that it allows in a
   host (`$`, `}`: idna 1.1.0 `AsciiDenyList::URL` does not list them; the `url` library's
   `domain_ok` takes letters, digits, `-`, `_`), inputs over 4096 bytes. Profile differential (`conformance/profile_cases.py`,
   seed 3, 2026-12-23, with the endpoint texts and their JSON-escaped forms): 13,320
   questions, 12,854 agree, 466 strict-url refusals, 0 other failures. The large reference
   differential (`diff.py`, seed 12, 2026-12-23) meets one more
   (`https://lo$alhost:9445`): `diff.py` prints it as `STRICT-URL`, and only because the
   same profile with that one character made a letter is accepted by both with the same
   digest. **An `xn--` host is the one a real deployment could
   meet**; the refusal is the `url` library's (`Error::Host`).
2. **An upper-case host passed directly to `kc_rpc::connect`**: the Rust takes an
   endpoint string and lower-cases it (`url::Url::parse`); `kc_rpc::connect` refuses
   it. Through `kc_profile` there is no difference (the `url` library lower-cases too).
3. **Point replies over 16 MiB** (`kc_state::point` with `max_bytes` above 16 MiB) are
   ResourceExhausted; the Rust admits up to `max_bytes` (64 MiB at most). niue-core
   calls `point` with 2 MiB.
4. **Lazy connect**: not a refusal, but a difference: the Rust fails at start on a
   wrong pin or unreachable server; here the first call fails.
5. Not stricter but missing: niue-core's `ReadGate` (2 GiB read budget over 32
   owners) is not ported.
6. **The bearer a call sends is bounded at 32768 bytes by `kc_rpc`, at 16384 by
   `kc_files`**, as in the Rust (`lib.rs:901`, `credentials.rs:106`).

Refusals that are the Rust's (condition 1 of the landing):

| refusal | Rust |
| --- | --- |
| empty pin list | kasumi-transport `lib.rs:612` `ensure!(!pins.is_empty(), "peer certificate pins missing")` |
| pins not a multiple of 32 bytes | unrepresentable: `BTreeSet<CertificatePin>` of 32-byte digests; a profile pin is `sha256:` + 64 hex (`profile.rs:211` `parse_pin`) |
| empty certificate chain | `lib.rs:71-73` `certificates_from_pem`, "TLS certificates missing" (via `TlsIdentity::from_pem`, `lib.rs:43-44`) |
| empty key | `lib.rs:45-46`, "TLS private key missing or malformed" |
| empty trust list | `lib.rs:409-411` `roots` → `certificates_from_pem`, "TLS certificates missing" |
| `server_name != host` | unrepresentable: `grpc_channel` (`lib.rs:641-667`) uses `endpoint.host_str()` (IPv6 brackets trimmed) for both `TcpStream::connect` and `ServerName::try_from` ("invalid RPC server name"); the profile has no TLS-name field and no `domain_name` override is used |
| `authority` other than `host[:port]` | unrepresentable: the origin is `endpoint.as_str()` (`lib.rs:668`), the port omitted when 443 |
| endpoint not an https origin | `lib.rs:648-657`, "native RPC endpoint must be an HTTPS origin" |
| bearer outside 1..32768 visible ASCII (connect) | kasumi-client `lib.rs:901-906` `authorized` → `ClientError::Authorization` |
| bearer file token outside 1..16384 after one final newline (profile) | kasumi-transport `credentials.rs:97-109` `token` |

## Public API

Every RPC function takes byte buffers and scalars and returns `kc_check::Answer`, a
`Copy` record of scalars:

| field | meaning |
| --- | --- |
| `ok` | true exactly when `kind == A_OK` |
| `kind` | `A_OK` 0, `A_RPC` 1 (gRPC failure), `A_INVALID` 2 (response failed the client's checks), `A_LOCAL` 3 (refused before sending), `A_BUSY` 4 (not sent: no connection slot before the deadline), `A_UNKNOWN` 5 (write outcome unknown), `A_CONFLICT` 6, `A_REJECTED` 7 (write rejected, settled by its receipt) |
| `grpc` | gRPC code (tonic numbering), 0 on success |
| `db` | Kasumi `ErrorCode` 1..16 (`E_INVALID_ARGUMENT` .. `E_AUDIT_UNAVAILABLE`, `kasumi_types` order) from `grpc-status-details-bin`, or of a rejection; 0 none |
| `sent`, `refused` | the request may have reached the server; the server provably did not process it (GOAWAY / REFUSED_STREAM) |
| `revision`, `count`, `policy_epoch`, `schema_epoch` | per function (receipt revision, rows, admitted epochs, document version) |
| `start`, `end` | the span of the output buffer `out` the function describes (JSON payload, document body, whole message) |

Connection (`kc_rpc`):

- `with_token(c, token) -> Option<Client>` (the same pools, another bearer; closing either
  closes both), `wipe_token(&mut c)`.
- `connect(host, port, server_name, authority, roots_pem, cert_chain_pem, key_pem, pins, bearer_token, workers) -> Option<Client>`
  (two pools, writes and reads, `workers` connections each, queue 64; 5 s TCP+TLS;
  ALPN h2 required; refusals in "Renames"); `origin_ok(host, port, server_name, authority)`;
  `close(&Client) -> bool`.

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
  `point(c, collection, id, max_bytes, incarnation, out)`,
  `query(c, request_json, limit, max_wire, out)`, `admit_capacity(c, request_json, tenant, digest, out)`,
  `mutate(c, batch_json, &Original, out)`, `lookup_receipt(c, &Original, deadline, out)`.
- kyc-vault: `mutate_conditional(c, batch_json, &Original, out)`; its reads and staged
  calls are `kc_rpc` calls with a 5 s deadline (reads) or none (staged).
- operator-gateway: `kc_rpc::read_snapshot` and `kc_rpc::mutate` with 5 s deadlines, no retries.
- `Original { idempotency_key, tenant, incarnation, principal, digest, targets }`.

Point reads (`kc_snapshot`, kasumi-client `snapshot_decode` for one document and no
queries): `point_limits(max)` (niue-core `point_limits`), `limits_ok`, `admit(data, l)`
(the token scan of `snapshot_decode/tokens.rs`: depth, nodes, string and number
budgets), `point_request(collection, id, l, out)` (the request JSON and its walk and
size bounds), `point_reply(data, collection, id, incarnation16, l) -> Point` (envelope,
admission, then the reply's exact shape: unknown fields refused, `trusted_leader_time_ms`
null, the binding's incarnation, exactly the asked key, `1 <= version <= revision`,
empty `queries` and `collection_epochs`), `point_read_set`. Outcomes `OK`, `EXHAUSTED`,
`DATA_LOSS`, `INVALID_ARGUMENT` as the Rust's `exhausted()`, `invalid()` and request
refusals.

Profiles (`kc_profile`): `load`, `require_binding`, `connect_with_unchecked_material`;
`MAX_PROFILE_BYTES` 128 KiB. Files (`files/`, `kc_files`): `read_file(path, maximum, private)`,
`load_file(path)`, `bearer(p)`, `connect(p, workers)`, `fresh(c, p)`; `MAX_PEM_BYTES` 1 MiB,
`MAX_CREDENTIAL_BYTES` 64 KiB, `MAX_BEARER_BYTES` 16384; `FileError { code, file, errno }`.

Pure helpers (`kc_check`): `error_code(name)`, `database_code(details)`,
`is_transient(a)`, `is_capacity(a, read)`, `is_audit_capacity(a)`, `pause_ms(attempt, r)`,
`name_ok`, `path_ok`, `push_target(out, collection, id)`, `targets_ok`,
`check_write_receipt`, `check_receipt`, `check_admission`, `fail`, `done`.

Placeholder map (service stubs in `niue-payments/niue-makoto/services`):

| placeholder | replacement |
| --- | --- |
| core `pending_kasumi` (state reads/writes behind the user routes) | `kc_state::read_snapshot`, `point`, `query`, `admit_capacity`, `mutate`, `lookup_receipt` |
| core `pending_kasumi_ping` | not one call: the service composes `kc_state::point(EVENTS, "audit-readiness-probe")`, `kc_state::point(IDEMPOTENCY, "audit-readiness-probe")`, then `kc_state::query` of the event query with limit 1 (niue-core `audit/native.rs:26`; the FI backend `audit/native.rs:130` with `"startup-probe"`) |
| fi_core `pending_kasumi_client`, fi_bank `pending_kasumi(collection, id)` | `kc_state::point` / `kc_rpc::get` / `kc_rpc::read_snapshot` and `kc_state::mutate` (fi-core uses niue-core's `KasumiState`) |
| kyc_vault `pending_kasumi_proto` | `kc_rpc` reads with a 5 s deadline, `kc_rpc::other` for staged calls, `kc_state::mutate_conditional` |
| operator_gateway `pending_kasumi_connect` | `kc_files::connect` in the server binary; in loopback tests `kc_rpc::connect` with the profile's pin |
| operator_gateway `pending_kasumi_read`, `pending_kasumi_probe` | `kc_rpc::read_snapshot` with a 5 s deadline and `max_json` 1 MiB; the N-key checks stay in the gateway |
| operator_gateway `pending_kasumi_mutate` | `kc_rpc::mutate` with a 5 s deadline, no retry |
| operator_gateway `pending_kasumi_load_profile`, `pending_kasumi_require_binding` | `kc_files::load_file` in the server binary, `kc_profile::require_binding` |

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
# the same two commands for the file reads (a package of its own, not covered by the above)
$K --package files check
$K --package files test --native --world ../tonic/conformance/world.json
# conformance: builds conformance/client and files/conformance/client, makes a throwaway PKI under target/conf-pki
# with ../tonic/conformance/make_certs.sh, runs every case against the Kasumi-shaped
# conformance/server.js, the 20 s mutation-deadline case and a 100,000-call leak run, then
# conformance/files.py, deletes the PKI. Needs /opt/homebrew/bin/node, python3.12, openssl; loopback only.
sh conformance/run.sh --slow --leak 100000
```

Reference differential (Python reference written from the Rust, standard library only,
and a Kamotsu driver, `conformance/ref_diff`, that answers the same questions; build
the driver with `$K --package conformance/ref_diff build` first):

```
python3.12 -I -B conformance/reference/selftest.py
python3.12 -I -B conformance/reference/diff.py conformance/ref_diff/target/debug/kasumi_client_ref_diff \
    --funcs tokens_admit,point_request,point_response,profile_load,profile_binding --cases 60000 --seed 12
python3.12 -I -B conformance/profile_cases.py conformance/ref_diff/target/debug/kasumi_client_ref_diff --seed 3
```

## Status (second landing)

Frozen compiler, on the staged copy, before the landing (logs `target/lane/logs/<name>.log`):

| run | result | log |
| --- | --- | --- |
| `kasumi_client` check | 16,899 obligations, 1,262 functions, 150 spec functions, 38 lemmas, 1,035 examples | `c-kc-check` |
| `kasumi_client` test --native | 1,057 of 1,057 in the interpreter; 929 agree natively, 0 disagree, 128 not run | `c-kc-test` |
| `files/` check and test | 17,038 obligations; 1,071 of 1,071; 939 agree, 0 disagree, 132 not run | `a-kf-check`, `a-kf-test` |
| conformance with `--slow --leak 100000` | `peer_test.js` 85, `run.py` 147, `files.py` 113 passed, 0 failed | `c-kc-leak` |
| differential against the Python reading of the Rust | `selftest.py` 184 of 184; `diff.py` 18,211 cases, 18,210 agree, 1 documented strict-url | `b-refself2`, `b-refdiff2` |
| consumers against the staged copy, check | gateway server and http driver, fi_cases live driver, fi_store shell client, core_fees store_io: exit 0 | `c2-*` |

In place after the landing: not run yet (landed 2026-12-23 23:23:51 JST; the files are the staged ones byte for byte).

## Conformance (`conformance/`)

`server.js` answers like KasumiData (Node `http2`, protobuf and gRPC frames written
by hand, TLS 1.3 with a client certificate required, the bearer token checked on
every call; the request's first field picks the case; it records each snapshot
attempt's arrival time and `grpc-timeout`). `client/` is a Kamotsu binary that calls
`kc_rpc` and `kc_state` from standard input (argv: host, port, CA, certificate, key,
bearer, pin file); `run.py` holds the cases.

**An empty trust list refuses and never falls back to the system's store** (protocol
review F1), `run.py` `trust`: with `SSL_CERT_FILE` and `SSL_CERT_DIR` pointing at the very
CA that signed the server, and the right pin, so that a fallback would connect: no trust
list and an empty trust file are refused at `connect`; a file with only a newline, with
text, or with a key and no certificate, and an unrelated CA, never get an answer and send
nothing; the control with the CA given answers. `kc_rpc::connect`'s contract states the
first (`roots_pem.len() == 0 ==> None`).

Point reads over the wire (`P`): document, absent, capacity then ok, and nine replies with
one thing wrong (other key, other id, newer than the revision, version 0, other
incarnation, unknown field, leader time, two documents, none), each DataLoss and asked once;
the server also checks that the request is serde_json's form byte for byte.

`files.py` (`kc_files`): fifteen permission modes, symbolic links, a FIFO, directories,
`/dev/null`, absent files, root's `/private/etc/hosts`, paths, sizes at and over each limit,
a file that grows while it is read. Each is answered by the driver and by the Rust's steps
written in Python with the same system calls, and the two must agree on the reason and the
bytes. Then a whole profile: loaded from its file, refused in each way, the token forms of
`credentials.rs`, `connect` naming the refused file, and one running client whose bearer
file is replaced, made readable to others, removed and put back between calls.

Cases of `run.py`: connect refusals (no pins), host given as a DNS name, two pins
with the right one second, a wrong pin (first call fails in the handshake, nothing
sent); snapshot envelope (ok, missing, length not matching the rest, reply over the
limit), Kasumi codes from `grpc-status-details-bin` (UNAVAILABLE, INDEX_REQUIRED,
RESOURCE_EXHAUSTED, NOT_FOUND), niue-core read retries (two capacity refusals then
ok, audit capacity, no retry on other codes, capacity until the 5 s deadline with
paced pauses, gRPC 8 without a Kasumi code, oversized reply retried; for the three
deadline cases either final answer is accepted and the server's arrival times must
show every attempt within 5 s of the first, each with a positive `grpc-timeout`),
query checks (rows over limit, row newer than the revision, rows with aggregates, row
without id, aggregates with cursor, unknown field), get (document, absent, other id,
version 0, NOT_FOUND), write receipt checks (contract, revision 0, unsorted, extra,
missing, entry revision, bad path, escaped paths, local target checks), niue-core
mutation (capacity resend, failure settled by receipt: committed, none, CONFLICT,
SEALED, bad receipt), kyc-vault conditional mutation, receipt checks (code, scope,
digest, digest without outcome, targets), capacity admission (each field check,
unknown field, duplicate member, over 4096, capacity retry), staged begin/append,
staged status, change feed, close lease, collections, an unimplemented RPC,
`grpc-timeout` on receipt lookups, how many times each case was sent.

**`run.py` against `peer.js`** (`peer: ...` cases): a write, its retained receipt and the
read that follows as one story, with digests the peer computes itself: insert and read back,
conflict, exact replay, an answer lost after and before the write, SEALED, capacity
refusals, a competing writer, a receipt of another digest or scope, a receipt that names
another document, point replies with one thing wrong, a page with its cursor; at the end the
peer must have seen only serde_json-form batches, authorized calls, a
`grpc-timeout` on every call but a mutation (as the Rust, `lib.rs:400-409`), and nothing
applied twice.

Leak run criteria (accepted by the coordinator): TCP sockets bounded by the 4 workers,
other descriptors constant, memory of the second half not above the first half's maximum
plus 1 MiB. Since 2026-12-23 the memory is the process's footprint (`ri_phys_footprint`:
resident, compressed and swapped pages; on Linux `RssAnon` + `VmSwap`), not its resident
size: on the swapping Mac the resident size of the live library went 6640, 1232, 4528 KiB
in one run and failed the case with no growth to find. A call with an unexpected answer is
printed with how long the machine stood still during it; it fails the case either way.

## The shared peer (`conformance/peer.js`)

One scripted Kasumi for the services' loopback runs, so that no lane writes its own: Node
built-ins only, 127.0.0.1 only, mutual TLS with the throwaway PKI of
`../tonic/conformance/make_certs.sh` (made per run, deleted after it). Its header lists the
options, the standard-input commands and the fault modes. `peer_test.js` asks it through its
port and compares each answer with the Kasumi source; `run.sh` runs it first.

It was built from two peers, both read whole on 2026-12-23. What each checks that the other
does not:

| | `fi_store/shell/conformance/push_server.js` | `fi_cases/conformance/live/peer.js` |
| --- | --- | --- |
| snapshots | several documents in one read | one document only; gives `collection_epochs` |
| batches | several operations | one put only |
| read sets | snapshot, document | also `collection` (data epoch) |
| replay of a committed key | answered from its receipt | **applied again** |
| faults | any status on each RPC; wrong replies (other key, version 0, unknown field, other incarnation); lost answers; repeated and empty cursors; bad row body | none |
| competing writers | one, by fault mode | the next N writes to a document |
| queries | one sort field, equality | also descending, ties by id |
| evidence kept | every reply printed for a reference check; the last read set and targets | counts of conflicts and commits |

What both had different from Kasumi (`ec0e5db0`), and `peer.js` here does as Kasumi:

- Another batch under a used key: `CONFLICT`, and the first receipt stays
  (`mutation_apply.rs:209-222`). Both accepted it; push_server.js answered it with the first
  batch's receipt.
- A rejection is retained and given again on a resend, and takes a revision
  (`mutation_apply.rs:356`). push_server.js evaluated the batch again.
- The digest is that of the typed batch's own serialization (`staged_digest`), not of the text
  received. Both hashed the text, so a client that keeps another form's digest passed.
- `collection_epochs` names only collections that a *query* read (`service.rs:1085`, `:1153`).
  fi_cases' peer gives one for a point read, which the Rust client and `kc_snapshot` refuse.
- Requests are refused as `deny_unknown_fields` types; a member twice is refused.
- Pages read the first page's snapshot and carry its revision; a cursor of another query is
  `CURSOR_EXPIRED` (`service.rs:3612-3626`). Both read the live store for each page.
- Numbers keep their digits (both passed bodies through `JSON.parse`, which rounds integers
  over 2^53).

What it leaves out, and refuses rather than imitates: staged transactions, change feed,
collections, capacity admission, `time_bounds`, `search`, `select`, aggregates, seek paging.
It does not check schemas, indexes (`INDEX_REQUIRED`), quotas, policies or audits, and
compares non-integer numbers as doubles.

To move a service's run onto it: `node peer.js PKI --token T --incarnation I` in place of the
lane's own file (`--log` prints `REPLY` lines, but for a snapshot the second field is the
reply *message*, not its JSON), `put COLL ID B64` (no version argument: versions are
revisions), `fault` as in push_server.js except `touch:COLL:ID`, which is `interfere COLL ID 1`,
and fi_cases' `seed` as one `puts COLL B64`. The lanes' own files are theirs to replace.

## Retry rules ported (niue-core/src/kasumi_state.rs, kyc-vault/src/kasumi_native.rs)

- Deadlines: reads, points, receipt lookups and capacity admission 5 s; mutation 20 s;
  receipt probe every 5 s while a mutation is refused for capacity.
- Capacity (`is_capacity`): gRPC 8 with Kasumi RESOURCE_EXHAUSTED; for bounded reads
  (snapshot, query, point) also gRPC 8 without a Kasumi code (the Rust `DecodeRejected`
  form: the envelope's over-limit length, a reply over the token budgets, a request
  over its limits refused locally). Audit capacity: Kasumi AUDIT_UNAVAILABLE with gRPC 14.
- Pauses: 10, 25, 50, then 100 ms, each plus `random mod base` (Rust: `base * U[0,1)`);
  a pause that would reach the deadline ends the loop with the last refusal.
- Mutation: only a capacity refusal is offered again; anything else (or the
  deadline) is ambiguous and settled by one receipt lookup within 5 s: committed,
  CONFLICT (`A_CONFLICT`), other rejection (`A_REJECTED`), or `A_UNKNOWN`. A call
  never sent (no slot before the deadline) is `A_BUSY`.
- Waiting for a connection: niue-core bounds in-flight RPCs with a FIFO semaphore of
  24 (`rpc_slot`, `kasumi_state.rs:707`, `timeout_at(deadline)` → `Busy`), and the
  channel buffers 64 in front of a concurrency limit of 64 (kasumi-transport
  `lib.rs:679-680`). Here each pool waits for a free slot until the call's deadline
  (in arrival order, as the Rust channel's buffer: `tn_pool`), then
  `A_BUSY` gRPC 4 with nothing sent, as niue-core's `Busy`. Neither side retries a call
  that waited out its deadline.

## Rust tests (item 7): kasumi-client and the services' Kasumi state modules

Inventory of the 104 tests (`target/rust_tests.tsv`, file, line, name, what it asserts).
"Ported" means the behaviour is in this library with a contract and the named check;
"reference" means the Python reference reproduces the test's concrete inputs and
outcomes (`conformance/reference/vectors/*.json`, `selftest.py` passes) but the Makoto
function it would check is not written yet.

Ported:

- `snapshot_decode/tokens.rs:407` scans_ignored_duplicate_and_shallow_tokens_before_serde:
  `kc_snapshot::admit`; its 10 vectors in the differential (`tokens_admit`).
- `snapshot_decode/tests.rs:91` exact_points_scope_order_and_revision_are_checked_before_values
  (6 vectors) and `:237` literal_marker_keys_and_nested_payloads_round_trip_as_ordinary_documents
  (1 vector): replayed as point reads (`point.json` point-001..007) through
  `kc_snapshot::point_reply`; the N-key forms of the same tests: reference only.
- `profile.rs:326` exact_private_profile_bytes_bind_identity_and_refresh_the_bearer,
  `:377` profile_loader_rejects_retired_shape_and_unsafe_files, `:399`
  database_profile_rejects_untrusted_endpoints_purpose_and_secret_files: the byte
  parts (`kc_profile::load`, `require_binding`; 18 vectors with the tagged-key test)
  in the differential; the file parts (owner-only mode, symbolic link, bearer refresh) in
  `conformance/files.py`.
- kasumi-transport `credentials.rs:128` replacement_is_fresh_and_failure_never_reuses_previous_secret:
  `kc_files::bearer`, `fresh` (`files.py`: the token forms, the replaced, loosened and
  removed bearer file).
- `snapshot_decode/transport.rs:392` framing_rejects_declared_size_compression_and_second_message_before_forwarding:
  `kc_rpc` bounded reads (DataLoss for compressed and second messages, ResourceExhausted
  for a declared size over the limit), conformance and tonic's framing cases.
- `snapshot_decode/transport.rs:403` bounded_envelope_rejects_duplicate_and_noncanonical_fields:
  `kc_rpc::read_snapshot` strict envelope (conformance: trailing, missing).
- `lib.rs:278` the_database_code_decides_before_the_grpc_code: `kc_check::database_code`,
  `is_capacity` examples.
- `lib.rs:265` a_cancelled_bounded_read_is_transient_whatever_its_variant: `kc_check::is_transient`.
- `mutation_receipt.rs:358` committed_reply_and_retained_outcome_require_exact_canonical_ordered_targets,
  `:480` duplicate_protobuf_version_entries_survive_raw_wire_and_fail_both_receipt_paths,
  `:515` non_mutation_write_replies_use_the_same_strict_row_decoder,
  `:555` rejected_and_absent_receipts_are_distinct_and_malformed_pairs_fail:
  `kc_check::check_write_receipt` / `check_receipt` (conformance: unsorted, extra,
  missing, entry revision, receipt none/rejected/bad code).
- niue-core `kasumi_state.rs:1115` only_effect_free_capacity_refusals_are_asked_again,
  `:1173` a_capacity_refused_original_is_offered_again_until_answered, `:1185`
  any_other_failure_is_never_resent, `:1204`
  a_retained_receipt_found_between_resends_settles_the_original, `:1211`
  resends_stop_at_the_deadline_and_leave_the_receipt_to_decide: `kc_state::mutate`
  (conformance: cap1ok resent once, failcommitted sent once, settled by receipt,
  20 s deadline).
- `kasumi_state.rs:1194` an_original_never_sent_is_reported_as_such and `:1069`
  a_read_still_queued_at_its_deadline_is_busy_and_never_sent: `A_BUSY` with
  `sent == false` (tonic conformance: deadline while queued, full pool waits to the
  deadline); no kasumi_client case drives a full pool.
- `kasumi_state.rs:875` projected_guard_matches_only_the_unchanged_full_point_and_its_snapshot_fences:
  `kc_snapshot::point_read_set` writes the read set; the test's own assertions are not
  reproduced yet.

Reference only (waiting on the rest of item 3: the N-key `read_response`, query
pages and token budget, staged status, collections): `snapshot_decode/tests.rs:26`,
`:275`, `:292`, `:330`, `:365`, `:398`, `:435`; `literal_decode/tests.rs:73`, `:105`,
`:146`, `:173`, `:191`; `snapshot_decode/request.rs:400`; `staged_status.rs:28`
rejects_foreign_status_scope_and_missing_original_identity (`staged.json`;
`kc_rpc::other(RPC_STAGED_STATUS)` returns the JSON unchecked).

Waiting on something else:

- Read budget (`ReadGate`, not ported): `kasumi_state.rs:990`, `:1004`, `:1027`,
  `:1043`, `:1092`; kyc-vault `kasumi_native.rs:341`; `snapshot_decode/tests.rs:74`,
  `:177`.
- Rust types only (map workspace accounting with no byte-level equivalent):
  `snapshot_decode/request.rs:438`, `:463`.
- Change feed literal decoding (`literal_decode/tests.rs:221`, `:514`, `:553`, `:610`):
  `RPC_READ_CHANGE_FEED` returns the envelope; the feed's event checks are not ported.
- `transport.rs:418` oversized_initial_status_headers_are_removed_before_tonic_can_decode_them:
  waits on h2 (the 16 KiB header-list cap; see "For h2").
- `lib.rs:291` a_database_answer_displays_its_code_instead_of_a_transport_failure and
  `:931` bearer_wire_value_is_unchanged_while_debug_is_redacted: Display/Debug text,
  no equivalent (the Answer carries codes only; the token is never printed).
- `mutation_receipt.rs:284` retained_outcome_requires_the_exact_body_read_set_preconditions_and_key,
  `:542` former_map_wire_is_not_a_first_release_receipt: partly in `check_receipt`; the
  body/read-set comparison needs the typed batch the caller holds.
- `kasumi_state.rs:1224` exact_installed_application_binding_refuses_cross_fi_and_central_aliases,
  kyc-vault `kasumi_native.rs:330` ledger_coordinates_cannot_select_a_vault_tenant,
  `:350` signed_tenant_limits_require_exact_bytes_and_positive_staging_bounds:
  service-side bindings over `require_binding`; they belong to core and kyc_vault.

Out of scope (46): `KasumiAuthorityPool`, `InstalledPool`, `KasumiClientPool` failover,
`KasumiLifecyclePool`, control topology, the high-level `Kasumi` handle,
`KasumiAdminClient` (security audit export, policy limits, schema), canonical intent
helpers (`decode_*_json`), `prepare_query_page`, `AdmittedResponse::into_shared_document`.
The services do not call them.

## For h2

The Rust client allows 64 KiB of response metadata (`max_header_list_size` 64 << 10;
the transport counts key + value + 64 per header, `snapshot_decode/transport.rs`, and
answers ResourceExhausted). `h2` caps a response header list at 16 KiB with no
setting. Request to h2's owner: make the response header-list limit a connection
setting (default unchanged), or raise it to 65536, and report an over-limit list as a
distinct error so that tonic can map it to ResourceExhausted. Until then a Kasumi
reply whose trailers exceed 16 KiB is refused here where the Rust accepts up to 64 KiB.

## Differences and unfinished work

1. JSON semantic checks of N-key snapshot replies (`snapshot_decode/semantic.rs`,
   `resources.rs`), of staged status (`staged_status::decode`) and of collection
   definitions are not done in Makoto: the JSON is returned for the caller. The point
   form (one key, no queries) is done (`kc_snapshot`). The Python reference has all of
   them (`snapshot.py`, `staged.py`, `collections_reply.py`, `query.py`).
2. Query: duplicate row ids, the revision of later pages and the token budget are
   not checked (reference: `query.py`).
3. Response header lists are capped at 16 KiB (the Rust client allows 64 KiB): "For h2".
4. (closed: the file reads are `kc_files`.)
5. Target key copies: `kc_rpc::connect` wipes its temporary copy of the private key;
   tonic wipes each worker's copy when the worker forgets its target (`forget_key`).
6. The services' call sites (`pending_kasumi*`) are switched over by the service lanes.
