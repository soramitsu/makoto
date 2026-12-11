# Definition of done of the services profile: checklist

`kotowari/09-services.md` §7, item by item, with the check that decides it. A test is named
`path::function`. `crates/kamotsu/tests/services_acceptance.rs::definition_of_done_names_existing_tests`
checks that every test named here exists.

Status words: **runs now** (expected to pass on the 0.1 toolchain and keep passing);
**ignored → Ln** (written, `#[ignore = "enabled by lane Ln: …"]`, un-ignore when Ln merges);
**not in L13** (decided outside the test suites of this lane; the owner is named).

| # | Item (09 §7) | Decided by | Status |
| --- | --- | --- | --- |
| 1 | `cargo build --workspace` and `cargo test --workspace` pass with no warnings | `RUSTFLAGS="-D warnings" cargo build --workspace --locked` and `cargo test --workspace --locked` | command; baseline at 82d5ba2 has 1 failing test (see the lane report) |
| 2 | Lean project builds for both preludes; forbidden-token check passes | `formal/lean/check.sh` | not in L13 (L7) |
| 3 | S2-22: the ch. 06 suite and `libraries/norito` keep byte-identical Core digests | `crates/kamotsu/tests/services_digests.rs::s2_22_the_01_suite_keeps_its_core_digests`, `crates/kamotsu/tests/services_digests.rs::s2_22_the_01_suite_keeps_its_01_manifests` | runs now (SPEC-QUESTION on norito and drop elaboration) |
| 4a | `amount` checks, releases and verifies under `makoto-linear/4`, Lean hidden, nothing open | `crates/kamotsu/tests/services_acceptance.rs::amount_passes` | ignored → L6 |
| 4b | `split` likewise | `crates/kamotsu/tests/services_acceptance.rs::split_passes` | ignored → L6 |
| 4c | `sorted` likewise | `crates/kamotsu/tests/services_acceptance.rs::sorted_passes` | ignored → L3 |
| 4d | `router` likewise | `crates/kamotsu/tests/services_acceptance.rs::router_passes` | ignored → L3 |
| 4e | `kvstore` likewise | `crates/kamotsu/tests/services_acceptance.rs::kvstore_passes` | ignored → L12 |
| 4f | `fees` likewise | `crates/kamotsu/tests/services_acceptance.rs::fees_passes` | ignored → L8 |
| 4g | `echo` likewise (`allow_partial = true`) | `crates/kamotsu/tests/services_acceptance.rs::echo_passes`, `crates/kamotsu/tests/services_acceptance.rs::echo_serves_a_loopback_client` | ignored → L11, L10b |
| 4h | every rejection fixture refused at the stated point | `crates/kamotsu/tests/services_acceptance.rs::amount_rejects_a_leading_plus`, `crates/kamotsu/tests/services_acceptance.rs::split_rejects_overlapping_halves`, `crates/kamotsu/tests/services_acceptance.rs::sorted_rejects_a_weak_cmp`, `crates/kamotsu/tests/services_acceptance.rs::sorted_rejects_a_missing_law`, `crates/kamotsu/tests/services_acceptance.rs::router_rejects_a_status_zero_handler`, `crates/kamotsu/tests/services_acceptance.rs::kvstore_rejects_push_without_reserve`, `crates/kamotsu/tests/services_acceptance.rs::fees_rejects_a_u64_product`, `crates/kamotsu/tests/services_acceptance.rs::echo_rejects_send_under_lock`, `crates/kamotsu/tests/services_acceptance.rs::echo_rejected_by_a_strict_partial_policy`; anchors: `crates/kamotsu/tests/services_acceptance.rs::mutant_anchors_occur_once` | ignored → L3, L4, L6, L8, L11, L12; anchors run now |
| 4i | every gate-level test refused at the stated point | `crates/kamotsu/tests/services_gate.rs::an_unmodified_release_carries_the_02_fields_and_verifies`, `crates/kamotsu/tests/services_gate.rs::intrinsics_entries_and_contract_digests_edited`, `crates/kamotsu/tests/services_gate.rs::a_runtime_component_digest_edited`, `crates/kamotsu/tests/services_gate.rs::the_runtime_table_changed_after_release`, `crates/kamotsu/tests/services_gate.rs::a_function_removed_from_partial`, `crates/kamotsu/tests/services_gate.rs::a_02_certificate_given_to_a_01_reader`, `crates/kamotsu/tests/services_gate.rs::a_02_package_with_the_01_profile` | ignored → L11 |
| 4j | every soundness fixture refused at the stated point (source fixtures) | every test of `crates/kamotsu/tests/services_soundness.rs`; inventory: `crates/kamotsu/tests/services_soundness.rs::every_fixture_is_driven_and_documented`, `crates/kamotsu/tests/services_soundness.rs::every_row_of_the_table_has_a_test`; S2-30: `crates/kamotsu/tests/services_soundness.rs::s2_30_manifest_01_host_call` | ignored → L2, L3, L4, L6, L8, L10a, L10b, L12; inventory and S2-30 run now |
| 4k | every soundness fixture refused at the stated point (Core fixtures) | `crates/kamotsu/tests/services_core.rs::s2_04_variant_projection_without_check`, `crates/kamotsu/tests/services_core.rs::s2_11_core_drop_of_moved_place`, `crates/kamotsu/tests/services_core.rs::s2_14_core_spawn_with_loan_parameter`, `crates/kamotsu/tests/services_core.rs::s2_21_core_write_through_shared`, `crates/kamotsu/tests/services_core.rs::s2_19_core_call_cycle` | ignored → L5 (S2-19 runs now) |
| 4l | the three host recipes | the tests of 4a to 4k on an arm64 macOS host and on each Linux `/2` recipe host | needs a Linux host per recipe; not runnable on this machine |
| 5 | `test --native` agrees with the interpreter for seeds 0 to 15; `kvstore` under allocation failure at every index | `crates/kamotsu/tests/services_acceptance.rs::amount_native_and_sanitized` (and `split_`, `sorted_`, `router_`, `kvstore_`, `fees_`, `echo_native_and_sanitized`), `crates/kamotsu/tests/services_acceptance.rs::kvstore_survives_every_allocation_failure` | ignored → L10a, L10b, L9 |
| 6 | `test --native --sanitize` clean on every package | the seven `*_native_and_sanitized` tests of item 5 | ignored → L10a, L10b |
| 7 | two release builds of `echo` byte-identical on each Linux recipe | `crates/kamotsu/tests/services_acceptance.rs::echo_release_is_reproducible` | ignored → L10b; the spec's claim needs Linux hosts |
| 8 | AGENTS.md native-proof qualification of every trusted-component change | the qualification of each trusted lane (L6, L8, L10a, L10b) | not in L13 |
| 9 | every library that called a host operation migrated off `uses io` and passes `kamotsu check` | lane L14's checks | not in L13 (L14) |
| 10 | framework packages meet §5 | their own repositories | not in L13 |
| 11 | X-1: export headers byte-identical to 0.1; C and Rust callers link and run | `crates/makotoc/tests/services_export.rs::x1_export_test_package_headers_are_unchanged`, `crates/makotoc/tests/services_export.rs::x1_native_string_header_is_unchanged`; C caller: `crates/makotoc/tests/cli.rs::public_library_abi_uses_manifest_ownership_and_preserves_c_layout` | export package runs now; native_string ignored → L14 (the 0.1 toolchain refuses it today with `O0914` for `sha2::compress`); Rust caller: no test yet (L15) |
| 12 | host-contract conformance suite on the three recipes | lanes L10b and L12 | not in L13 |
| 13 | proof economy: cold and warm times recorded; warm checks search only changed closures; byte-identical evidence | lane L16 | not in L13 |
| 14 | wording rules of ch. 00 §3 and ch. 05 §11.5 | the wording tests of the ch. 06 suite (for example `crates/kamotsu/tests/transfer.rs`) extended by L11 | not in L13 |

Proposed fixtures beyond 09 §4 (each listed as a spec addition in the lane report):
S2-33 to S2-42 (source, `tests/fixtures/services/`), S2-43a, S2-43b and S2-44 (Core,
`services_core.rs`).
