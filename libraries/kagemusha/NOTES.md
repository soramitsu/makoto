# kagemusha: Kagemusha wallet data model and encodings (Makoto 0.2)

## Changes for consumers (core_kagemusha, iroha_core_zk/enrollment)

- 2026-12-19 13:12:41: landed in one step after `check`, native tests and
  conformance passed in a private copy (`target/codecs/`). New dependency
  `iroha_pasta = { path = "../iroha_pasta" }`; new module `kg_verify`; new public
  constants and functions in `kg_challenge`, `kg_permit` and `kg_credential`.
  No existing public function, constant or struct changed its name, signature or
  contract.

## State at the usage stop (2026-12-23)

Written 20:40. Nothing is half-landed and nothing was committed.

1. **Live**: the library as of 12-19 (`src/`, `conformance/`); only this file changed. **Staged**:
   `target/v5/kagemusha`, the package to land (seven new modules, four suites). Its `check` and
   native tests passed today; its suites decide the landing.
2. **Runs** (started in the background, logs stay):
   - step 1b, `target/runs/steps/1b-library.sh`, running at 20:40; it stops at its first failure and
     decides whether the library may land:
  - `target/runs/kg_policy-build.log`: 11:08, last line: `Wed Dec 23 11:08:37 JST 2026`
  - `target/runs/kg_policy-db4e1e46.log`: 19:40, last line: `Wed Dec 23 19:40:15 JST 2026`
  - `target/runs/kg_policy-8ad73c5c.log`: 20:13, last line: `Wed Dec 23 20:13:18 JST 2026`
  - `target/runs/kg_asset_evidence-build.log`: 20:21, last line: `Wed Dec 23 20:21:50 JST 2026`
  - `target/runs/kg_asset_evidence-db4e1e46.log`: 20:23, last line: `Wed Dec 23 20:23:14 JST 2026`
  - `target/runs/kg_asset_evidence-8ad73c5c.log`: 20:24, last line: `Wed Dec 23 20:24:42 JST 2026`
  - `target/runs/kg_marker-build.log`: 20:39, last line: `run.sh: machine guard: 419 GB disk free, 32341 MB swap in use; waiting (pid 9906)`
  - `target/runs/kg_marker-db4e1e46.log`: no log yet
  - `target/runs/kg_marker-8ad73c5c.log`: no log yet
  - `target/runs/kg_v5-build.log`: no log yet
  - `target/runs/kg_v5-db4e1e46.log`: no log yet
  - `target/runs/kg_v5-8ad73c5c.log`: no log yet
     Read at 20:45: `kg_policy` and `kg_asset_evidence` passed for both revisions with every wrong
     reference reported (11 of 11, 23 of 23). `kg_marker` and `kg_v5` were still to come.
   - `target/runs/steps/after-1b.sh`, log `target/runs/steps/after-1b.log`: waits for step 1b, then
     runs steps 2 to 6 of the table below one by one and lands nothing. One `end <script> exit <n>`
     line per step; it is finished at `chain complete`.
3. **Landed but not verified in place**: nothing.
4. **Next**, from this directory: read `target/runs/steps/after-1b.log`, then
   `/opt/homebrew/bin/python3.12 -I target/runs/steps/land-library.py` (dry run: names what is
   missing or failed). If it names nothing, the same with `--go`, then check, native tests and the
   live conformance in place. If a suite failed, fix `target/v5/kagemusha` and run
   `sh target/runs/steps/1b-library.sh` in the background, output to a file under `target/runs/`.

## In progress (2026-12-23, 19:10): read this to take over

The Mac restarted at 11:18 and every run died. Surveyed at 18:42 (`target/runs/steps/survey.py`):
552 source, notes and manifest files whole, none empty or cut. Finished before the restart, on
the package to land: `check` 10,962 obligations (579 functions, 186 spec functions, 15 lemmas,
846 examples); `test --native` 858 agree, 0 disagree, 0 not run natively, no `differs`; the
`kg_policy` driver built (its code signature still verifies; the sha256 in a build log never
equals the file's, so do not compare it).

One lane holds this library, `iroha_core_zk/enrollment` and
`niue-makoto/services/core_kagemusha`. Its runs are scripts in `target/runs/steps/`, started
one at a time in the shell tool's background mode; each compiler run in them goes through the
shared limiter and writes the log named below. A script ends at its first failure.

| step | script | logs | on success | on failure |
|---|---|---|---|---|
| 1, **resumed 18:46** | `1b-library.sh` (the four suites; check and native had passed) | `target/runs/<suite>-build.log`, `<suite>-<revision>.log` | land the package below | fix in `target/v5/kagemusha`, run again |
| 2 | `2-service-baseline.sh` | `core_kagemusha/target/runs/base23b-check.log`, `base23-conformance.log`, `base23-native.log` | the totals go into its NOTES and to the coordinator (README row) | the live package broke under a library that moved: report it |
| 3 | `3-enrollment-dev.sh` | `enrollment/target/v5/check4.log` | step 4 | fix in `v5/dev/src`, copy the same files to `v5/enrollment/src` |
| 4 | `4-enrollment.sh` | `enrollment/target/v5/combined-check.log`, `driver-build.log`, `compare*.log` | native tests, then "Takeover" in `iroha_core_zk/NOTES.md` says what stops the landing | fix there |
| 5 | `5-service-dev.sh` | `core_kagemusha/target/v5/{input-check,input-build,input-conformance,ta-check}.log` | check the whole `target/v5/pkg`, land it | fix in `input_dev`/`ta_dev`; `ckg_wire` and `ckg_time_anchor` must stay equal in all three copies |
| 6 | `6-other-baselines.sh` | `fi_transport/target/runs/base23-*.log`, `enrollment/target/runs/base23-*.log` | totals into NOTES | report it |

**The package to land** is `target/v5/kagemusha`: the live files, byte-equal, and seven modules
(`kg_app_policy`, `kg_enrollment_policy`, `kg_asset_scope`, `kg_evidence`, `kg_marker`,
`kg_account_v5`, `kg_originals_v5`) with four suites in `conformance/<suite>/`. Without the two
`_v5` modules it passed `check` today (10,401 obligations). To land: `python3.12 -I
target/runs/steps/land-library.py` says what stands in the way (a missing or failed log of step
1, a live file that changed since), and with `--go` copies the 14 source files and the four
suites and writes the module list. Then run check, native tests and the live conformance again
in place, and write "Changes for consumers". `v5/gen_spec.py` must not be run again: the files it wrote
were edited after it.

No new module is written before the compiler has checked the staged ones.

19:10: the coordinator's `-0` check is done: no difference in the port, one in the live enrollment
Python reference, corrected ("Minus zero" in `core_kagemusha/NOTES.md` and in
`iroha_core_zk/NOTES.md`). Both live comparisons passed on the drivers of 12-19; steps 2 and 6
repeat them with drivers built today, now expecting 7325 and 12,959 records. This library reads
no JSON. Step 1 is still in its first comparison (`kg_policy`, `db4e1e46`): a load of 200 makes it slow, not hung.

Disk, 2026-12-23 18:55: removed by explicit path `target/v5/{dev,xdg-cache}` (its two modules are
byte-equal in the package to land) and lane E's stores under
`enrollment/target/lane-e-kg-*/.../xdg-cache` (merged before into `target/merge23/xdg-cache`,
which step 1 uses). Lane E's sources stay. After the landing `target/merge23` and `target/v5` can
go, once `conformance_v5/compare.py` and `compare_request.py` in the enrollment staging name the
live `kagemusha/conformance/{kg_policy,kg_marker}/compare.py` instead of `merge23`.
`target/runs/steps/audit.py <spec files>` lists public functions without both kinds of example.

## Drift: Iroha `db4e1e46` to `8ad73c5c` (compared 2026-12-23)

The modules below were written against `db4e1e46`. The current revision is
`8ad73c5c`. Compared with `git diff db4e1e46 8ad73c5c -- <source>`; no Rust was
built or run. Nothing here was deleted: a form that changed gets a new module or
function whose name ends in `_v5`, and the old one keeps its name.

| Module | Between the two revisions |
|---|---|
| kg_bytes | no Rust source: unchanged |
| kg_crc64 | unchanged (CRC-64/XZ) |
| kg_frame | unchanged for every frame this module writes: the header, the schema hashes and the flag rule are the same. The rule itself matters now, see "The flag byte" below |
| kg_keys, kg_time_anchor, kg_certificate, kg_scheme, kg_credential, kg_digest, kg_refusal, kg_verify | unchanged: no byte of `kagemusha_wallet_v1/{keys,policy,identity,digest,poseidon,enrollment_refusal}.rs` differs |
| kg_challenge | unchanged code; its `account_digest` is an opaque 32 bytes here, but the VALUE changes for every account, because the account frame changed |
| kg_permit | the 713-byte permit is unchanged; `originals_digest` (seven frames) is the `db4e1e46` form. `8ad73c5c` takes eight |

What did change in the files these modules come from: `kagemusha_enrollment_permit_v1.rs`
(seven originals became eight) and `ledger_finality.rs` (not ported). What changed
under them: `AccountId`. At `db4e1e46` an account holds its key (79-byte payload); at
`8ad73c5c` it is a 50-byte commitment (58-byte payload), so the key travels beside it as
a `PublicKey` original.

`fixtures/kagemusha/wallet_v1_vectors.json` changed values, not structure: the account,
the challenge and every id, marker and signature derived from them.
`wallet_enrollment_policy_v1_vectors.json` is byte-identical at both revisions.

### The flag byte of an AccountId frame is 0x00

norito `core.rs` `finalized_encode_flags` keeps the compact-length flag `0x02` only when
the payload emitted a compact length. The `8ad73c5c` AccountId payload is a count and 50
raw bytes, so its frame carries flags `0x00`; the Rust payer account frame in
`wallet_v1_vectors.json` shows it (98 bytes, byte 39 zero). `kg_frame::check_header` and
`seal` know only `0x02`: they refuse, or write wrongly, such a frame. Anyone who frames an
AccountId at `8ad73c5c` needs this. The `PublicKey` frame keeps `0x02`.

### The owner's commits `cfee8fe` and `8680a1c` (niue-payments, 2026-12-23)

They hold no middleware. `cfee8fe` adds a command-line tool that encodes the wallet scheme
registration (`niue-deploy/native-tools/src/bin/kagemusha-scheme-frames.rs`); `8680a1c` adds
the Python steps that register it (`niue-deploy/scripts/taira-kagemusha-scheme.py` and its
test). No service links either, so this port does not cover them. Judged from the messages
and file lists; the 341 and 229 lines themselves were not reviewed.

## Poseidon (iroha_pasta): used here since 2026-12-19 13:12

`kg_verify` calls `iroha_pasta` (`pasta_hash::fp_hash_packed_bytes`,
`pasta_field::fp_to_repr`, `pasta_hash::fp_hash_with_domain_reduced`);
`kg_digest` builds the Poseidon input items (`packed_items`,
`signed_object_items`). core_kagemusha's `ckg_time_anchor` wires the same two
uses for its own flow:

- `signing_message(domain, transcript)` = `Some(pasta_field::fp_to_repr(
  pasta_hash::fp_hash_packed_bytes(domain, &transcript)))` (P_bytes; `kgwcert1`
  certificate body, `kgwcred1` credential body, `kgwtanc1` time-anchor body). The
  Request domain (`kgwrqst2`) is not P_bytes (it is `fp_hash_with_domain_reduced`
  over the request-terms items) and is not ported.
- `certificate_digest(certificate)` = `pasta_hash::fp_hash_with_domain_reduced(
  kgwocrt1, signed_object_items(P_bytes(kgwcert1, body), signature))`.

Every value passed to `iroha_pasta` is public (certificate, credential and anchor
transcripts, signatures, digests): the library is not constant time and gets no
secret. A certificate set of two or more is ordered by certificate digest in
unsigned byte order (Rust `[u8; 32]` ordering, byte 0 first);
`kg_verify::set_validate` checks it.

Known answers, all at Iroha `db4e1e46` in `fixtures/kagemusha/wallet_v1_vectors.json`
(read with `git show db4e1e461d8eb75c1c3254fb69379a3214be5a95:<path>`):

| What | Where in the fixture | Value |
| --- | --- | --- |
| `P_bytes(kgwcert1, 108-byte body)` | `poseidon.signing_messages[0]` (`body_hex`, `digest_hex`) | `10d3e2b33cdd065f3087ad6f19a47523e14d68210a5394c88ed323d613abc81b` |
| `P_bytes(kgwcred1, 468-byte body)` | `poseidon.signing_messages[1]` | `52b26acdb7dd6614c01608540986fd6ee55d25bad7e7e3c933ea7c0e912c8e0e` |
| `P_bytes(kgwtanc1, 138-byte body)` | `poseidon.signing_messages[9]` | `074af23ddff0894ec1d6c67dfb497dc8419290091d9e585423e55dce4f3df903` |
| all 15 signing messages | `poseidon.signing_messages` | |
| certificate digest `kgwocrt1` | `object_digests` (`object` = payer issuer certificate; `message_hex`, `signature_hex`, `items`, `digest_hex`) | `e528d6121f48dedcbc8dad69eb4a8f1f9c3ef2b6886b4e89f7d078d4e0ebdc21` |
| credential digest `kgwocrd1` | `object_digests` (payer credential) | `4a4dbddde05a78c6df6710c25e9a761de8bec36022302dc546785662ca21c913` |
| time-anchor digest `kgwotim1` | `object_digests` (time anchor) | `885d4e7259a177e1f8b346a72538c75ce2740a285540f6350d6ff73764dd0710` |
| general `P(domain, items)` | `poseidon.kats` (58) and `poseidon.packing` (7) | |

Checked end to end in core_kagemusha's conformance (`kat/signing-message/*`,
`kat/certificate-digest/*`): all 15 P_bytes signing messages of the fixture
through the Makoto driver; the payer issuer certificate's `kgwocrt1` digest
through the driver (its frame rebuilt from the fixture's `kgwcert1` body and the
object-digest signature), which is also the `issuer_certificate` field (bytes
512..544, `e528d612…`) of the niue-core claim fixture
`niue-core/tests/fixtures/time-anchor-claim-data.json` (the 609-byte payer
credential frame); all 10 object digests in the Python reference (iroha_pasta's
`rp57.py`); and the vector certificate's digest. The role-3
signer certificate in `conformance/vectors.json` (signature `d1acbea7…`) is not
the payer issuer certificate (signature `233c5d33…`); its digest
`4ef64abb…` comes from the Python Poseidon only.

Lane: the byte encodings of every signed or hashed Kagemusha structure that
Niue Pay's Central Core uses (iroha_data_model `kagemusha` and
`kagemusha_wallet_v1` at Iroha `db4e1e46`), for `niue-payments/niue-makoto/services/core_kagemusha`.

Plain directory (no `.git`), untracked. Depends on `../p256`, `../sha2` and (since
13:12 on 2026-12-19) `../iroha_pasta`.

## Status (2026-12-19)

- Inherited from an agent cut off at 23:15 on 2026-12-18. Files were partial
  and unreviewed. Reviewed on takeover: nothing reaches the network, installs,
  deletes or touches git; the conformance driver only reads stdin.
- Baseline 09:46: `check` passed, 3846 obligations, 202 functions, 292 examples.
- Added on 2026-12-19: `kg_crc64` (CRC-64/XZ, the frame payload checksum),
  `kg_credential` (the issuer-signed wallet credential: frame check, transcript,
  payload writer), `kg_frame::seal` (header with length and CRC over the
  payload), `kg_scheme::frame_scheme_id` (scheme_id of a canonical scheme frame).
- The inherited conformance driver had never compiled: four E0655 call forms
  (a `&mut` call inside an expression) and five unchecked narrowing casts
  (`p1 as u8`, `p1 as u32`). Fixed; ops 30-39 added. `compare.py` (missing)
  written.
- Last runs, in the working tree after the codec landing (sources and
  Kamotsu.toml dated 13:12:41; no file of the library or of `p256`, `sha2`,
  `iroha_pasta` changed after the runs started at 13:14; frozen compiler):
  - `check` (13:13, store `target/xdg-cache`): passed, 6448 obligations,
    399 functions, 119 spec functions, 15 lemmas, 561 examples, nothing open
    (`target/runs/check-codecs-1.log`).
  - `test --native` (13:14): 573 of 573 in the interpreter; 573 agree
    natively, 0 disagree, 0 not run; `grep -c differs` prints 0
    (`target/runs/native-codecs-1.log`).
  - conformance with build (13:14, store `target/xdg-cache-conf`): 9075
    records, 9371 checks, 0 mismatches, including the niue-core fixture
    credential (`target/runs/conformance-codecs-1.log`).
  - Before landing, the same files passed in a private copy (`target/codecs`,
    since removed): check 6448 obligations; native 573 of 573, differs 0;
    conformance 9075 records, 9370 checks (the niue fixture check could not
    find its path from the copy), 0 mismatches.
- Earlier runs after the `p256` change of 11:59:08 (before the codecs):
  check 4714 obligations, native 332 of 332, conformance 7484 records, 0
  mismatches (`target/runs/*-p256-1159.log`).

## Commands (one line each)

```
K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu
P=/Users/takemiyamakoto/soramitsudev/makoto/libraries/kagemusha
XDG_CACHE_HOME=$P/target/xdg-cache $K --package $P check
XDG_CACHE_HOME=$P/target/xdg-cache $K --package $P test --native > $P/target/runs/native.log 2>&1; grep -c differs $P/target/runs/native.log
cd $P/conformance && XDG_CACHE_HOME=$P/target/xdg-cache-conf /opt/homebrew/bin/python3.12 -I compare.py --kamotsu $K
```

The conformance command builds `conformance/` (about two minutes) and runs the
driver; `--no-build` reuses the last build. `kamotsu test` passes an example
whose observed outcome differs from the stated one and only prints `differs`:
the grep must print 0 (a note from a dependency belongs to its owner).

## Conformance: what was used

No Rust build. `conformance/vectors.json` is a value-for-value subset of the
Iroha fixtures `fixtures/kagemusha/wallet_v1_vectors.json` and
`enrollment_service_v1_vectors.json` at db4e1e46 (read with `git show`). Two
parts:

1. Known answers through the driver: schema hashes of all 30 frame types and
   the library's six schema constants; header, CRC, check, seal and payload
   writer of the scheme, certificate, time-anchor and credential frames; the
   scheme, certificate (`kgwcert1` vector) and time-anchor (`kgwtanc1`)
   transcripts; the credential transcript (`kgwcred1`); all 21 H(role, body)
   digests (two need a 16 KiB scratch: op 38); 7 Poseidon packings; 10
   signed-object item lists; 16 signatures and their high-S twins, 6 signature
   boundaries, 9 + 16 public keys; CRC of 7 envelopes (after their 8-byte
   alignment padding) and 11 enrollment-service frames; the scheme id of the
   scheme frame. The niue-core fixture `time-anchor-claim-data.json` is the
   vectors' credential, byte for byte.
2. A Python re-implementation of the Rust rules (Norito compact-length layouts,
   P-256 key and low-S signature forms, Pallas field form, validate()) on a
   mutation corpus: every byte of each canonical frame flipped (resealed and
   not), truncations, extensions, oversize, field substitutions (zero fields,
   versions, high-S, r or s out of range, off-curve keys, wrong SEC1 tags,
   non-canonical field elements, unknown role and evidence tags, bad network
   ids, other provider contract), certificate sets of 0-4 elements, and random
   inputs for every small function. The permit has no frozen vector in Iroha;
   its records follow the Rust test's fixed digests and assertions.
3. Ops 40-66 (the codecs of 13:12:41; `run_codecs` in the driver, split from
   `run` because one else-if chain may nest at most 64 levels, E0129):
   - 40-47 `kg_verify`: signing_message, payload_transcript and digest,
     certificate_digest, scheme_decode_canonical, certificate_verify(_role),
     set_validate, set_certificate. The Python side uses the Poseidon model
     `iroha_pasta/conformance/kagemusha/rp57.py` (imported by path), the
     P-256 reference of this file, and the vector certificate and scheme;
     mutations re-sign with a test key generated in Python.
   - 48-57 `kg_challenge`: payload shape and check, frame check, digests,
     writers, challenge_digest, enrollment_id, wallet_id (SHA-256 domains of
     the Rust source).
   - 58-63 `kg_permit`: frame shape, body validity, transcript, signing
     message, decode_canonical, originals_digest (seven frames; op 63 takes
     the seven originals concatenated in `a` and their lengths as seven
     big-endian u16 in `b`). The permit layout is derived from the Rust
     structs (no vector exists), so these records check the port against
     the Python layout, not against Iroha bytes.
   - 64-66 `kg_credential`: validate, decode_canonical, verify_enrollment
     (op 66: `b` = scheme || certificate || payment key (65) || challenge,
     with the scheme and certificate lengths in p1 and p2 and the challenge
     offset in p3).

## Modules

| Module | Rust source (Iroha db4e1e46) | Content |
|---|---|---|
| kg_bytes | — | exact compare, zero runs, LE integers, bounded copies |
| kg_crc64 | norito `crc64` (CRC-64/XZ) | payload checksum of a frame |
| kg_frame | norito canonical frame | 40-byte NRT0 header, schema hashes, schema preimage, seal |
| kg_keys | kagemusha_wallet_v1/keys.rs | canonical P-256 key (SEC1 65) and low-S signature; Pallas field canonical |
| kg_time_anchor | kagemusha_wallet_v1/policy.rs | time-anchor transcript, payload writer, canonical frame check |
| kg_certificate | kagemusha_wallet_v1/identity.rs | signer certificate and certificate set |
| kg_scheme | kagemusha_wallet_v1/identity.rs | scheme transcript, payload, frame check, network id rule, scheme id of a frame |
| kg_credential | kagemusha_wallet_v1/identity.rs | wallet credential: frame check (decode), transcript, payload writer, `validate`, `decode_canonical`, `verify_enrollment` (verify plus the enrollment checks) |
| kg_digest | kagemusha_wallet_v1/digest.rs, poseidon.rs | H(role, body) SHA-256; Poseidon input items (the permutation is iroha_pasta's) |
| kg_refusal | kagemusha_wallet_v1/enrollment_refusal.rs | refusal code table |
| kg_permit | kagemusha/kagemusha_enrollment_permit_v1.rs | pre-key permit transcript, signing message, scope/originals digests; the 713-byte frame (`frame_shape`, `frame_body_valid`, `frame_transcript`, `frame_signing_message`), `decode_canonical` (decode and verify), the seven-frame `originals_digest` |
| kg_challenge | kagemusha_wallet_v1/identity.rs | challenge, enrollment-id, wallet-id transcripts; the challenge codec (241-byte frame, 201-byte payload: shape, check, digests, writers), `challenge_digest`, `enrollment_id`, `wallet_id` |
| kg_verify | kagemusha_wallet_v1/identity.rs, digest.rs | Poseidon signing message and certificate digest; scheme `decode_canonical`; certificate `verify` and `verify_role`; certificate-set `validate` (with digest order) and `certificate()` |

## Stable for iroha_core_zk (Iroha lane E), 2026-12-19

Lane E builds the enrollment code (`libraries/iroha_core_zk`) on this data model
and writes its requests under "For kagemusha" in `libraries/iroha_core_zk/NOTES.md`.
These modules are stable to call: their function names, argument and result
types and contracts will not change without a note under "Changes for consumers"
first.

| Module | Public functions | Caveat |
|---|---|---|
| kg_certificate | role_valid, transcript, write_payload, payload_shape, check_payload, check_frame, set_payload_bytes, check_set_frame, write_single_set_payload, set_is_single | `check_set_frame` is structure only; `kg_verify::set_validate` adds the digest order |
| kg_permit | window_valid, body_valid, transcript, signing_message, scope_label_len, scope_preimage, scope_digest, original_bound, originals_append | no frozen Iroha vector for the permit; records follow the Rust test |
| kg_challenge | challenge_valid, challenge_transcript, enrollment_key_transcript, wallet_id_transcript | |
| kg_credential | kind_valid, check_frame, transcript_from_frame, write_payload | |
| kg_digest | wallet_digest_preimage, wallet_digest, packed_item_count, packed_items, signed_object_items | |

### Codecs for lane E's "For kagemusha" items 5-10 (landed 13:12:41)

Each landed after `check`, native tests and conformance passed in the private
copy, and is stable from that moment (results for the working tree under
"Status"). Result codes are in each module's header comment.

| Item | Rust (db4e1e46) | Makoto | Notes |
|---|---|---|---|
| 5 | challenge codec (`KagemushaWalletEnrollmentChallengeV1` as niue-core stores it: `decode(bytes, 1024)`), `challenge_digest`, `enrollment_id`, `wallet_id` | `kg_challenge`: `SCHEMA`, `PAYLOAD_BYTES` 201, `FRAME_BYTES` 241, `MAX_BYTES` 1024, `payload_shape`, `check_payload` (decode plus validate), `check_frame`, `payload_digests`, `write_payload`, `write_frame`, `payload_challenge_digest` (its own version), `challenge_digest` (six digests, version 1), `enrollment_id`, `wallet_id` | the last two return `Option` and are proved `Some` |
| 6 | `KagemushaWalletSchemeV1::decode_canonical`, `validate`, `scheme_id` | `kg_verify::scheme_decode_canonical(frame, expected_scheme_id)`; validate is `kg_scheme::check_frame`; the id is `kg_scheme::frame_scheme_id` | frame checks decide version and fields together, before the id (both refuse) |
| 7 | `KagemushaWalletSignerCertificateV1::verify`, `verify_role`, `certificate_digest` | `kg_verify::certificate_verify(certificate, scheme)`, `certificate_verify_role(certificate, scheme, role)`, `certificate_digest(frame)`, `payload_digest(s, at)` | role is the Norito index (1 Enrollment, 3 RegulatoryPolicy, 4 TimeAnchor, 5 Artifact) |
| 8 | `KagemushaEnrollmentPermitV1::decode_canonical(bytes, scheme, certificate)` (decode and `verify`), `kagemusha_enrollment_permit_originals_digest_v1` (seven frames) | `kg_permit::frame_shape`, `frame_body_valid`, `frame_transcript`, `frame_signing_message`, `decode_canonical(permit, scheme, certificate)`, `originals_digest(e1, scheme, app, policy, certificate, account, asset)`; field offsets `*_AT` | layout derived from the Norito rules the other vectors pin (no permit vector at db4e1e46); eight frames: see below |
| 9 | `KagemushaWalletCredentialV1::decode_canonical`, `validate`, `verify_enrollment` | `kg_credential::decode_canonical(frame, expected_scheme_id)`, `validate(frame)`, `verify_enrollment(credential, scheme, certificate, challenge, challenge_at, payment_key)` | the evidence fact rules are private helpers here; the public Evidence API is lane E's item 11 |
| 10 | `KagemushaWalletCertificateSetV1` decode, `validate`, `certificate(digest, role)` | `kg_verify::set_validate(set)` (structure via `kg_certificate::check_set_frame`, then strictly ascending digests, unsigned byte order), `set_certificate(set, digest, role)` (payload offset, -1 missing, -2 role, -3 not canonical), `set_entry_at(i)` | |

The challenge is not a standalone object in iroha_data_model; niue-core stores
it as `canonical_challenge_base64` and decodes it with a 1024-byte limit, which
is what `kg_challenge::check_frame` follows (decode plus validate). Inside a
permit body the same 201 payload bytes follow the LEB128 length `c9 01`.

### Seven or eight originals

The enrollment code follows Iroha db4e1e46, whose
`kagemusha_enrollment_permit_originals_digest_v1` takes seven frames (E1,
Scheme, app policy, enrollment policy, Enrollment certificate, `AccountId`,
asset scope; bounds 1024, 512, 1024, 1024, 512, 4096, 1024).
`kg_permit::originals_digest` ports those seven. At Iroha ec5c2f08f3 (which
niue-core builds against by path) it takes eight: the account's `PublicKey`
frame is inserted after the `AccountId` frame as tag 7 (bound 1024) and the
asset scope moves to tag 8 (bound 1024); the domain, the per-frame
`tag || LE64(len) || original` form and every other bound are unchanged. So an
eight-frame port is one more argument and one more `absorb` call, and every
digest differs from the seven-frame one. Between db4e1e46 and ec5c2f08f3 nothing
else changed in `kagemusha_enrollment_permit_v1.rs` or in `identity.rs`.

## Lane E modules

Iroha lane E adds NEW modules to this directory and owns them (prefix `kg_`):
the app and enrollment policies, AssetScope, the account side, Marker, Evidence,
the Android root-set projection. It develops each in a private copy, lands a
module only when it checks, adds only its own line to `modules`, and does not
edit the modules above. None has landed as of 13:12 on 2026-12-19.

| Module | Owner | Landed | Content |
|---|---|---|---|

## Missing / pending

- The credential and time-anchor object digests (`kgwocrd1`, `kgwotim1`) and
  credential signing are not wired: the issuer flow that signs them waits on
  iroha_core_zk. Verification of the credential signature is in
  `kg_credential::verify_enrollment`.
- `validate_replacement_of` (renewal) of the credential is not ported (nobody
  asked for it).
- The asset scope (`KagemushaWalletAssetScopeV1`) holds an `AssetDefinitionId`,
  an Iroha type: its codec is lane E's (see "Lane E modules").
- Envelope frames (`KagemushaWalletEnvelopeV1`) pad their payload to 8 bytes;
  `kg_frame::check_header` requires `length == len - 40` and so refuses padded
  frames. No Kagemusha object Core uses is padded.
- Poseidon examples cannot run in the interpreter (10,000,000-step limit): the
  `kg_verify`, `kg_permit::decode_canonical` and `kg_credential::verify_enrollment`
  examples stop before Poseidon; their accepting paths are covered in
  conformance only (ops 40-47, 62, 66).

## Compiler notes

- `kg_credential::write_payload` first failed with nested-quantifier and
  one-layer-equation limits when 28 copies and 34 length bytes sat in one body;
  split into helpers of 12-14 steps each it proves.
- `example` with a `&mut` buffer must state its final contents (`[..] => [..]`).
