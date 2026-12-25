# iroha_json port notes (lane D)

New 0.2 library (plain directory, no repository yet) for NIUE-SURFACE.md
item 15: the Norito JSON forms of the Iroha identifier and numeric types
Niue serialises, over `serde_json`.

## State at the usage stop (2026-12-23)

Lane D (Iroha). T is `libraries/ivm_abi/target/lane-d`; the whole lane's state
is in the same section of `ivm_abi/NOTES.md`.

1. **Live**: `src/` unchanged on 12-23; only this file was edited. **Staged
   only**: `call_arguments_json` with `conformance/contract_calls/`, in
   `T/devjson/iroha_json`. It has never been compiled.
2. **Runs**: none queued.
3. **Landed but not verified in place**: nothing.
4. **Next step**: after `call_arguments` of `ivm_abi` is proved (`bash T/num.sh
   check3`): `bash T/next.sh 0 T/logs/js/check1.log bash T/js.sh check1 check`,
   then `bash T/js.sh d1 driver` (231 cases). It lands only after lane A's
   `account_commitment`.

## Which Rust revision each module matches (2026-12-23)

The specification is now niue-payments HEAD with Iroha `8ad73c5c`
(`rust-sibling-pins.env` since niue-payments a0dee4c, 12-21); this port was
written against Iroha `db4e1e46`, an ancestor 1,495 commits earlier. Read with
`git diff db4e1e46 8ad73c5c -- <path>`; "unchanged" means an empty diff.
Modules verified against `db4e1e46` are kept as they are; new forms are added
beside them.

| Module | At `8ad73c5c` |
| --- | --- |
| `account_id_json` | Changed: the I105 literal encodes the 50 ID bytes of a commitment; the text codec (sentinel, alphabet, checksum) is the same. A literal of the embedded form is refused in Rust. Waits for lane A's commitment module; this module stays the embedded form. |
| `asset_id_json` | Changed through its account part only; the `<definition>#<account>` form and the `#dataspace:<id>` suffix are the same (`asset/id.rs` changed its binary writer, same bytes). |
| `numeric_json` | Same texts accepted and written (`parse_canonical_number` replaces the parse-and-compare in `numeric.rs`). |
| `hash_json` | Unchanged text and JSON forms (`hash.rs` changed its binary writer, same bytes). |
| `public_key_json` | `multihash.rs` unchanged. |
| `asset_definition_id_json`, `chain_id_json`, `data_space_id_json`, `name_json`, `network_id_json`, `proposal_id_json` | Unchanged (`chain.rs`, `topology.rs`, `name.rs`, `domain.rs`, `id.rs`, `occurrence.rs` have empty diffs; `asset/id.rs` changed only for AssetId). |

## Why a separate library

The brief asked for `<type>_json` modules in the libraries that own the
types. Those libraries (`iroha_data_model`, `iroha_primitives`) are 0.1, and a
0.1 package may depend only on 0.1 libraries (K0003), while `serde_json` is
0.2. So the modules live here, a 0.2 library that depends on `serde_json`,
`norito`, `iroha_data_model` and `iroha_primitives`. When the owned
libraries move to 0.2 the modules can move into them unchanged. The JSON
front end of contract argument records (item 14) belongs here for the same
reason.

Wanted catalog entry (for the owner; lane D does not edit sources.toml): a
`[libraries.iroha_json]` record once this directory gets a repository.

## Public API

Each `read` takes the span of one JSON string token (from `json_scan::parse`
or `json_read::get`) and decodes its escapes first, as Rust's
`parse_string` does; non-strings are refused. Each `write` appends one JSON
string with a `json_write::Writer` (raw UTF-8, minimal escapes, which is what
Norito writes for these texts); a value with no literal returns false and
leaves the writer and output unchanged.

| Module | Functions | Rust (Iroha db4e1e46) |
| --- | --- | --- |
| `account_id_json` | `read(data, value, discriminant, out, at)`, `write(w, out, account, start, end, discriminant)`, `LITERAL_MAX` | `FastJsonWrite`/`JsonDeserialize for AccountId`, account.rs:205-272 |
| `asset_definition_id_json` | `read(data, value) -> [u8; 16]`, `write(w, out, id)` | asset/id.rs:84-115 |
| `asset_id_json` | `read(data, value, discriminant, out, at) -> ledger_literal::AssetId`, `write(w, out, definition, account, start, end, discriminant, scoped, dataspace)` | asset/id.rs:162-200, `parse_literal_parts` (trims) |
| `numeric_json` | `read_quantity`, `write_quantity`, `read_numeric`, `write_numeric`, `struct Numeric { negative, value: Quantity }` | numeric.rs:2120-2144 (Quantity), 3072-3100 (Numeric) |
| `network_id_json` | `read(data, value) -> [u8; 32]`, `write(w, out, hash)` | id.rs:133-158, hash.rs:267-340 |
| `chain_id_json` | `read(data, value, out, at)`, `write(w, out, label, start, end)` | iroha_model_base chain.rs:107-125, `validate_chain_id` |
| `hash_json` (2026-12-19) | `parse_hex(text, start, end)`, `format_hex(hash, out, at)`, `read_hex(data, value)`, `write_hex(w, out, hash)` (Display/FromStr: 64 hex, optional `0x`/`0X` and either case on input, lower case on output); `read_literal(data, value)`, `write_literal(w, out, hash)` (Norito JSON `hash:<UPPER>#<CRC-16>`) | iroha_crypto hash.rs:28-54 (Display), 273-281 and 432-440 (FromStr), 312-356 (JSON), norito literal.rs |
| `proposal_id_json` (2026-12-19) | `parse(text, start, end)`, `read(data, value)`, `write(w, out, id)`: 64 lower-case hex, nonzero (MultisigProposalId and MultisigProposalNonce) | iroha_executor_data_model isi/multisig/occurrence.rs:5-95 |
| `data_space_id_json` (2026-12-19) | `read(data, value) -> u64`, `read_lane(data, value) -> u32` (a JSON number: digits only, no sign or leading zero), `parse_decimal(text, start, end)` (the same rule on text, for Niue's decimal-string dataspace), `write(w, out, id)` | iroha_model_base topology.rs:19-270, norito `parse_u64` |
| `public_key_json` (2026-12-19) | `read(data, value, out) -> public_key_text::Key`, `write(w, out, curve, key, start, end)`: the canonical bare multihash (`ed0120<UPPER>` for Ed25519) | iroha_crypto lib.rs:2662-2751, multihash.rs:148-177 and 237-283 |
| `name_json` (2026-12-19) | `read_name(data, value, out)`, `write_name(w, out, text, start, end)`, `read_domain(data, value, out, at)` (lenient read, canonical lower-case output) | iroha_model_base name.rs:157-448, domain.rs:57-333 |

The literal rules themselves are the existing checked functions
(`account_address::{decode, literal}`, `asset_literal::definition`,
`ledger_literal::{format_definition, asset_id, format_asset_id, network_id,
format_network_id}`, `quantity::{parse_decimal, write_decimal}`,
`chain_label::valid`).

Differences from Rust (all stricter: Rust accepts, the port refuses):
- `read_numeric` refuses the single magnitude 2^511 (Rust's least mantissa
  is -2^511; `Quantity` stops at 2^511-1).
- `hash_json::read_literal` refuses the body `0X<64 upper-case digits>`,
  which Rust's Hash JSON reader takes (its checksum then covers
  `hash:0X...`); NetworkId's reader refuses it too.
- `public_key_json` admits keys through `public_key_text::admitted`: BLS G2
  (`bls_small`), GOST and Aigis keys are refused.
- `name_json` takes ASCII only: Rust admits non-ASCII names already in NFC
  and IDNA domain labels (`例え.テスト` reads as `xn--r8jz45g.xn--zckzah`).
  The rule stands in one place, `iroha_data_model::ledger_literal::name`:
  1 to 255 bytes, each `!` to `~`, none of `@`, `#` and `$`. For ASCII that is
  exactly `Name::validate_canonical` (iroha_model_base name.rs at 8ad73c5c:
  no control, bidirectional or white-space character, the same three
  forbidden, and every ASCII text is in NFC). What it refuses beyond the Rust
  is every name with a byte over 127, so no name is read as another one.
  Also used by `isi_transparent`, `identifier_commitment` and
  `ledger_metadata` there (search of 2026-12-23).

## Where Iroha types cross JSON in the Niue services (survey 2026-12-19)

Read from the Rust services in niue-payments (niue-core with its binaries,
operator-gateway, niue-fi-core/backend with its binaries, kyc-vault) and
their fixtures (`niue-core/tests/fixtures`, `niue-fi-core/fixtures/iroha`).
Counts are call sites that parse or format the type next to JSON
(approximate, from a search excluding tests). No service derives serde on
an Iroha type: every DTO holds strings and converts by hand, except one
Norito `JsonDeserialize` struct (`ToriiMultisigSpecResponseDto`,
backend multisig.rs:2459). `operator-gateway` has no Iroha type at all.

| Type | JSON form in use | Calls (core / fi backend / kyc-vault / CLIs) | Example call sites | Service packages | Here? |
| --- | --- | --- | --- | --- | --- |
| AccountId | I105 literal string (Display), parsed with `parse_encoded` | 94 / 240 / 10 / 28 | native_browser_http.rs:124, validation_fee_statement.rs:117, backend multisig.rs:942-4408, registration.rs:1664, kyc handlers.rs:291 | core_native, core_fees, fi_admin, fi_registration, fi_core, kyc_vault, torii_adapter, tools | yes, `account_id_json` |
| Hash, HashOf<T> | mostly 64 lower-case hex (Display); the Norito literal in registration.rs:2002-2142 and Torii bodies | 49 / 50 / 0 / 6 | native_browser_finality.rs:546-750, native_browser_multisig.rs:208, validation_fee_enforcement.rs:185, backend multisig.rs:2306, registration.rs:1781 | core_native, core_fees, fi_admin, fi_registration, fi_core | yes, `hash_json` (new) |
| ValidationFee*/RetailFee*, FeePaymentIntent, GovernanceCertificateV1, MultisigSpec, RamLfeOutputOpening | the type's own Norito JSON | 54 / 32 / 0 / 13 | institutional_fee_api.rs:75, validation_fee_statement_store.rs:73, backend validation_fee_submission.rs:326 | core_fees, core_native, fi_admin, fi_registration, tools | no: composite records. The fee records' JSON is in `core_fees` (services README); MultisigSpec is Iroha lane A's (`iroha_executor_data_model`) |
| NetworkId | checked literal `hash:<UPPER>#<CRC>` | 28 / 15 / 0 / 11 | iroha_client.rs:255, client_config.rs:46, backend iroha_client.rs:97, kasumi_idempotency.rs:97 | torii_adapter, core_fees, core_native, fi_store, fi_core, tools | yes, `network_id_json` |
| PublicKey | multihash (Display) in backend multisig and config; raw 32-byte lower-case hex in browser flows (not an Iroha form) | 31 / 26 / 0 / 8 | native_browser_http.rs:124-134, native_browser_account.rs:34, backend multisig.rs:1827, registration.rs:1551 | core_native, fi_admin, fi_registration, tools | yes, `public_key_json` (new); raw hex is `hash_json::format_hex`-like and stays in the services |
| AssetDefinitionId | Base58 string | 22 / 16 / 0 / 6 | native_browser_fees.rs:51, validation_fee_parliament.rs:349, backend validation_fee_submission.rs:331 | core_native, core_fees, fi_bank, fi_core | yes, `asset_definition_id_json` |
| Name, DomainId | plain string | 10 / 19 / 0 / 0 | native_browser_scope.rs:70, backend native_mint_request.rs:35, identifiers.rs:164 | core_native, fi_registration | yes, `name_json` (new, ASCII) |
| MultisigProposalId | 64 lower-case hex | 14 / 9 / 0 / 0 | native_browser_multisig.rs:208, backend multisig.rs:830 | core_native, fi_admin | yes, `proposal_id_json` (new) |
| Json, Metadata | Norito JSON held on chain | 9 / 13 / 0 / 0 | validation_fee_enforcement.rs:219, backend registration.rs:3637 | core_fees, core_native, fi_registration | no: `canonical_json` in iroha_data_model (lane A/B) |
| DataSpaceId, LaneId | number in Norito JSON; decimal string in the services' own JSON | 9 / 12 / 0 / 2 | native_browser_http.rs:133, native_browser_scope.rs:23, backend registration.rs:3891 | core_native, fi_registration | yes, `data_space_id_json` (new) |
| Quantity, Numeric | canonical decimal string | 14 / 4 / 0 / 0 | native_browser_fees.rs:165, redemption_evidence.rs:166, backend fi_policy_state.rs:261 | core_native, core, fi_bank | yes, `numeric_json` |
| InstructionBox | base64 of the framed InstructionBox | 3 / 1 / 0 / 2 | native_browser_http.rs:924, backend main.rs:3328 | core_native, fi_core, tools | no: Iroha lane A (iroha_executor_data_model notes: `write_canonical_base64_json`) |
| ChainId | string | 4 / 2 / 0 / 6 | bin/kotodama_deploy.rs:30, bin/localnet_seed.rs:235 | tools | yes, `chain_id_json` |
| AssetId | `<base58>#<i105>` | 5 / 2 / 0 / 0 | native_browser_http.rs:1058, redemption_evidence.rs:166 | core_native, core | yes, `asset_id_json` |
| ContractAddress | `irohac1...` string | 5 / 0 / 0 / some | validation_fee_parliament.rs:349, native_mint_completion.rs:318 | core_fees, core_native | no: its literal is Iroha lane A's |
| PrivateKey (exposed) | multihash string | 1 / config only / 0 / 1 | main.rs:1962, bin/localnet_seed.rs:225 | core, tools | no: secret keys belong in configuration loading (iroha_config notes, `Config::load`) |

Forms that differ from Display, which callers must pick deliberately:
Hash (Display lower-case hex; Norito JSON the checked literal), DataSpaceId
(Norito JSON a number; the services write a decimal string), NetworkId (two
call sites write raw lower-case hex of its bytes in a field named
`network_id`: validation_fee_reconciliation.rs:387 and its binary), PublicKey
(browser flows use raw Ed25519 hex). The fixtures under
`niue-fi-core/fixtures/iroha` (TypeScript tests only) use full-width kana
I105 literals and the non-canonical amount `125.00`; both are refused here as
in Rust.

## For other lanes (what to call)

- For core_native, core_fees, fi_admin, fi_registration, fi_core: a hash
  in the services' own JSON is `hash_json::read_hex` / `write_hex`; a hash in
  a Norito JSON body (Torii replies, the fee records' JSON) is
  `read_literal` / `write_literal`. `parse_hex` / `format_hex` work on text
  outside JSON (paths, headers).
- For core_native and fi_admin: `proposal_id_json::{parse, read, write}`.
- For core_native, fi_admin, fi_registration, tools: `public_key_json::read`
  (payload to `out[0..len]`, `Key.curve` 1 for Ed25519) and `write`.
- For core_native and fi_registration: `data_space_id_json::read` for Norito
  JSON numbers, `parse_decimal` after `json_read::string` for the decimal
  strings the services write.
- For core_native and fi_registration: `name_json::read_name` and
  `read_domain`.
- For Iroha lane A: InstructionBox, MultisigSpec and ContractAddress JSON
  stay yours; nothing here duplicates them.
- For Iroha lane C: Norito JSON error text is not here. The Rust texts
  (norito lib.rs:701-922) are `JSON error: <text> at byte <offset> (line
  <l>, col <c>)` for positional errors, with line and column 1-based and the
  column counted in bytes, and the bare message for type-level errors
  (`Message`). The type-level messages of the forms here are listed with
  each function's Rust reference in the table above (for example
  ``literal `{c}` checksum mismatch (expected {crc:04X})``,
  `multisig occurrence identity requires 64 lowercase hexadecimal digits`,
  `invalid public key`). The functions here answer accept or refuse only.

## Checks

```sh
libraries/ivm_abi/conformance/lane_d/check.sh iroha_json
```

checks this library in the committed in-place closure (default: every
library at the tip of its fix/native-check branch, plain directories from
their working trees). Result on 2026-12-19 (frozen kamotsu
`target/head-d5d61bd`): check passed, 1,464 functions, 380 spec functions, 65
lemmas, 1,066 examples, 25,448 obligations (the whole closure). In the
services export (MODE=export) it also passed: 1,315 functions, 932 examples,
22,936 obligations.

Conformance: `conformance/json_forms` (driver and `compare.py`) compares
reads and writes with the Iroha address vectors (fixtures/account/
address_vectors.json, positive and negative), definition and NetworkId
literals pinned by Rust tests, the AssetId, Numeric and ChainId rules, and
`niue-fi-core/fixtures/iroha/balances.json`. It prints the
`niue-fi-core/fixtures/iroha/accounts.json` account ids as observations only.

```sh
DRIVERS=iroha_json/conformance/json_forms libraries/ivm_abi/conformance/lane_d/check.sh drivers
```

`compare.py` builds the driver natively by default and falls back to the
reference interpreter (`kamotsu run`) when the build is refused; it prints
which ran (`runner: ...`). `--native` and `--interpreter` force one. The
fallback exists for the frozen compiler's `mk_s128` fault (C0712, AGENTS.md):
the native build failed on 2026-12-19 until the closure's type numbering
moved at 12:26, after which the frozen compiler builds it. The interpreter
stops a run after 10,000,000 steps (K0507) and one I105 decode or render
takes about three million, so it sends records in chunks (3 with an account
literal, otherwise 60), halving a chunk that hits the limit; a single record
over the limit prints `STEP LIMIT` and fails its case.

Results on 2026-12-19:
- Interpreter (lane D, services-export closure, 62 min): 233 of 244 matched;
  ten cases of the one large multisig vector hit the step limit, and one
  case was wrong in compare.py (the all-digit NetworkId cannot be
  lower-cased; the case is now skipped).
- Native (coordinator, committed in-place closure, 12:05-12:36, frozen
  compiler, same binary as the fix-only compiler): "All 243 cases matched";
  the driver itself checks with 26,483 obligations.
- The two `accounts.json` ids print `E`. Lane A settled it: Rust refuses
  full-width kana too (address.rs, test
  `i105_rejects_fullwidth_iroha_kana_inputs`), so the Niue fixture is wrong
  and this port is right; it is on the owner's list.

Run on 2026-12-19 14:00-14:31 for the hash, proposal id, dataspace, public
key and name modules (developed in a copy, check.sh `DEV_DIR`, then copied
here in one step):
- library check (committed in-place closure, frozen kamotsu): passed, 1,577
  functions, 1,136 examples, 26,771 obligations.
- `conformance/text_forms` (new driver, 13 operations): frozen-compiler
  check of the driver 26,852 obligations; the frozen compiler's native build
  is refused (C0712, `mk_s128`: Core type 128 is a struct `{u8, u64, u64,
  u64}`), and a first-dependency package of 129 fieldless enums did not
  move it (still C0712), so the binary is **built with the fix-only compiler
  `makoto/target/services-build/bin-s128/kamotsu`** (AGENTS.md, case 2):
  "All 1410 cases matched (rule 525, rust 842, stricter 43)". The Rust cases
  are verbatim vectors of hash.rs, literal.rs, occurrence.rs, topology
  tests, lib_tests.rs, multihash.rs, name.rs and domain.rs at db4e1e46, the
  183 `genesis.public_key` and `genesis.expected_hash` files kagami wrote
  (see iroha_genesis NOTES for their provenance) and Niue fixtures
  (`retail_fee_native_policy_v1.json`, `native_contract_call_v1.json`).
  One Rust vector was mislabelled in the first run and corrected: the SM2
  text of multihash.rs `test_encode_sm2_public_key` tests only the text
  encoding; its point is not on sm2p256v1, so Rust's PublicKey refuses it
  as this port does.
- `conformance/json_forms` after these modules joined: frozen-compiler
  check of the driver 27,140 obligations; the frozen compiler's native
  build is refused again (C0712; the new modules moved the numbering), so
  it is **built with the fix-only compiler** as well: "All 243 cases matched
  the Rust fixtures and rules".
