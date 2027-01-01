"""Check the exact obligations reopened by isolated edits to linked host trials."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[3]), str(HERE.parent)]
from libraries.studies.configuration.controls import edit, outcomes
from libraries.studies.qualification import isolated_env, require
from report import inventory, read_export


AMOUNT_TEST = "decimal_text_is_canonical_and_output_is_atomic"
FLAGS_TEST = "reject_inconsistent_codeword_or_padding"
ARITHMETIC_ASSERTIONS = [
    ("quantity", AMOUNT_TEST, "assert q.magnitude[0] == 1 && q.scale == 28;",
     "assert q.magnitude[0] == 1 && q.scale != 28;", "s14.assert.1"),
    ("quantity", AMOUNT_TEST, "assert len == Some(30);", "assert len != Some(30);", "s25.assert.1"),
    ("quantity", AMOUNT_TEST, "assert out[i] == text[1 + i];", "assert out[i] != text[1 + i];", "s30.assert.1"),
    ("rs16", FLAGS_TEST, "assert !flags;", "assert flags;", "s27.assert.1"),
]

CONFIGURATION = [
    *ARITHMETIC_ASSERTIONS,
    ("operator_profile", "read", "length == 0", "length == 1", "s19.postcondition.1"),
    ("operator_profile", "read_policy", "length >= 4096", "length > 4096", "s14.postcondition.1"),
    ("handshake_config", "ticket_window", "minimum < lifetime", "minimum <= lifetime", "s9.postcondition.1"),
    ("handshake_config", "puzzle", "difficulty <= 32", "difficulty <= 33", "s29.postcondition.1"),
    ("nexus_baseline", "defaults", "commit_window_slots: 2", "commit_window_slots: 1", "s1.postcondition.1"),
    ("quantity", "parse_decimal", "data[start] == 48", "data[start] == 49",
     "s31.postcondition.3", "s35.postcondition.2"),
    ("quantity", "scan_next", "let digit = byte - 48;", "let digit = byte - 47;",
     "s31.postcondition.1", "s40.postcondition.1"),
    ("quantity", "write_decimal", "if !valid(value) {\n        return None;",
     "if !valid(value) {\n        return Some(0usize);", "s4.postcondition.1"),
    ("quantity", "output_character", "return 46;", "return 44;", "s7.postcondition.1"),
    ("quantity", "checked_add", "arithmetic(a, b, false)", "arithmetic(a, b, true)",
     "s1.postcondition.2"),
    ("quantity", "checked_sub", "arithmetic(a, b, true)", "arithmetic(a, b, false)",
     "s1.postcondition.2"),
    ("quantity", "checked_mul_count", "carry = column / 256;", "carry = column / 512;",
     "s43.assert.1"),
    ("quantity", "at_most", "return false;", "return true;",
     "s8.postcondition.1", "s8.postcondition.2"),
    ("quantity", "at_most", "!= Ordering::Greater", "!= Ordering::Less", "s23.postcondition.2"),
    # Preserve the eight original test assertions across inserted proof steps.
    ("numeric_frame", "nominal_types_and_negative_decimal_canonicality",
     "first == Some(46);", "first == Some(45);", "s13.assert.1"),
    ("numeric_frame", "nominal_types_and_negative_decimal_canonicality",
     "ok && !nominal by", "ok && nominal by", "s20.assert.1"),
    ("numeric_frame", "nominal_types_and_negative_decimal_canonicality",
     "second == Some(46);", "second == None;", "s35.assert.1"),
    ("numeric_frame", "nominal_types_and_negative_decimal_canonicality",
     "assert !trailing;", "assert trailing;", "s39.assert.1"),
    ("numeric_frame", "signed_and_unsigned_words_round_trip_at_the_scalar_limits",
     "buf[52] == 51 by", "buf[52] == 50 by", "s12.assert.1"),
    ("numeric_frame", "signed_and_unsigned_words_round_trip_at_the_scalar_limits",
     "buf[52] == 0 by", "buf[52] == 1 by", "s23.assert.1"),
    ("numeric_frame", "signed_and_unsigned_words_round_trip_at_the_scalar_limits",
     "z == Some(44usize)", "z == Some(45usize)", "s34.assert.1"),
    ("numeric_frame", "signed_and_unsigned_words_round_trip_at_the_scalar_limits",
     "assert small == None", "assert small != None", "s38.assert.1"),
]

PEER_BYTE = ("peer_id", "read_pairs", "start + 12 + 2 * i", "start + 13 + 2 * i",
             "s1.invariant_preserved.3", "s17.bounds.1")

FRAMING = [
    ("block_entries", "count_digit", "return count;", "return 1;", "s2.postcondition.1"),
    ("block_wire", "option_matches", "+ 128 * prefix[2] as usize;", "+ 127 * prefix[2] as usize;",
     "s51.postcondition.5"),
    ("block_header", "confidential", "return data[start + 0] == 1", "return data[start + 0] == 0",
     "s83.postcondition.2"),
    ("httparse", "digit", "&& b <= 57", "&& b < 57", "s5.postcondition.1"),
    ("httparse", "number", "if !digit(b) {", "if !digit(48u8) {", "s6.invariant_preserved.1", "s15.overflow.1"),
    ("httparse", "response", "chunked || data[7] != 49 ||", "chunked || data[7] == 49 ||",
     "s83.invariant_preserved.3"),
    ("peer_id", "offset_roundtrip_and_short_buffer", "decoded == Some(key)", "decoded != Some(key)",
     "s19.assert.1"),
    ("peer_id", "rejects_noncanonical_record", "invalid == None", "invalid != None", "s29.assert.1"),
    PEER_BYTE,
    ("version_diagnostic", "short_fields_for", "(n + 13) as u8", "(n + 12) as u8", "s6.postcondition.1"),
    ("version_diagnostic", "read_unsupported", "if data[at + i] != fields[i]", "if data[at + i] == fields[i]",
     "s32.invariant_preserved.2", "s43.postcondition.3"),
    ("version_diagnostic", "write_unsupported", "out[at + k] = fields[k];", "out[at + k] = fields[0];",
     "s33.invariant_preserved.2"),
    ("version_diagnostic", "write_unsupported", "data[error.raw.start + i];", "data[error.raw.start + 0];",
     "s46.invariant_preserved.4"),
    ("peer_id", "read_header", "data[start + 10] != tag", "data[start + 10] == tag",
     "s45.postcondition.1", "s47.postcondition.1"),
    ("peer_id", "count_high_clear", "if data[start + i] != 0", "if data[start + i] == 0",
     "s1.invariant_preserved.2", "s9.postcondition.1"),
    ("peer_id", "bls_key_checks_the_tag_width_and_complete_record",
     "assert key == Some([0u8; 48])", "assert key != Some([0u8; 48])", "s40.assert.1"),
    ("peer_id", "secp_key_requires_its_own_tag_width_and_compressed_prefix",
     "assert ok != None && compact", "assert ok == None && compact", "s39.assert.1"),
]

SELECTORS = [
    ("sumeragi", "global_size", "n >= 4 && n <= 31", "n >= 4 && n < 31",
     "s19.postcondition.1", "s19.postcondition.3"),
    ("sumeragi", "signer_bit", ">> (seat % 8)) & 1) == 1", ">> (seat % 8)) & 1) == 0",
     "s13.postcondition.2"),
    ("sumeragi", "exact_signers_prefix", "if (bits & 1) != 0 {", "if (bits & 1) == 0 {",
     "s38.invariant_preserved.3"),
    ("sumeragi", "exact_signers_prefix", "(bitmap[used - 1] >> remainder) != 0",
     "(bitmap[used - 1] >> remainder) == 0", "s30.postcondition.2", "s67.postcondition.2"),
    ("sumeragi", "exact_signers_prefix", "count == quorum(n)", "count != quorum(n)", "s67.postcondition.2"),
    ("compact_record", "word", "if w.next == span.end", "if w.next != span.end",
     "s15.postcondition.1", "s15.postcondition.2"),
    ("certified_outputs", "selected", "keys[i * 32 + j] == key[j]", "keys[i * 32 + j] != key[j]",
     "s14.invariant_preserved.2"),
    ("certified_outputs", "delegated_shortfalls_require_explicit_holder_and_signer_membership",
     "direct && delegated", "direct && !delegated", "s16.assert.1"),
    ("certified_outputs", "foreign_asset_custody_and_zero_mint_require_the_original_signed_instruction",
     "!burn && !mint && settlement", "!burn && !mint && !settlement", "s17.assert.1"),
    ("certified_outputs", "malformed_certificate_preserves_destination",
     "decisions == [29u8; 3]", "decisions != [29u8; 3]", "s9.assert.1"),
    ("certified_outputs", "commitment_counts_require_nonzero_root_and_count",
     "&& invalid == None", "&& invalid != None", "s13.assert.1"),
    ("keyed_lookup", "right", "\n    offset == 0 ||", "\n    offset != 0 ||",
     "s28.shift.1", "s32.postcondition.1"),
    ("keyed_lookup", "valid_requests", "|| c == 46) {", "|| c == 47) {", "s48.invariant_preserved.2"),
    ("keyed_lookup", "valid_requests", "    start == used", "    start <= used",
     "s94.postcondition.1", "s94.postcondition.2"),
    ("keyed_lookup", "search_bits_separate_prefixes_delimiters_and_key_endings",
     "assert table_start && delimiter && !delimiter_high", "assert table_start && delimiter && delimiter_high",
     "s12.assert.1"),
    ("state_rows_query", "selection_batch", "packed, start, mid, end, i == 0",
     "packed, start, mid, end, i != 0", "s42.invariant_preserved.1", "s42.invariant_preserved.2",
     "s42.invariant_preserved.3", "s51.precondition.2"),
]

RELAY = [
    ("soranet_session", "put", "dst[at + i] = src[start + i]", "dst[at + i] = src[start + 0]",
     "s22.invariant_preserved.2"),
    ("soranet_session", "relay_ciphertext", "0, &msg, 214, 1088);", "0, &msg, 213, 1088);",
     "s7.postcondition.1", "s7.postcondition.2"),
]

RECORDS = [
    ("version_wire", "open_with_raw", "input.start + 1", "input.start + 0", "s49.postcondition.1"),
    ("version_wire", "encode", "out[at] = 1;", "out[at] = 2;", "s30.invariant_entry.2"),
    ("version_diagnostic", "raw_size", "size + 8;", "size + 7;", "s27.postcondition.1"),
    ("compact_record", "reader", "span.end <= data.len()", "span.end < data.len()", "s12.postcondition.2"),
    ("compact_record", "field", "r.at = s.end;", "r.at = s.start;", "s9.postcondition.3"),
    ("keyed_lookup", "row_fits", "&& end <= used && mid - start <= 256 && end - mid <= 4096",
     "&& end <= used && mid - start <= 256 && end - mid <= 4097", "s19.postcondition.1"),
    ("keyed_schema", "install_index", "Some(mid)", "Some(hi)", "s27.postcondition.1"),
    ("keyed_schema", "emit_field", "size - at < 4", "size - at < 3", "s24.overflow.1"),
    ("numeric_frame", "negative_decimal", "let mut rem: u16 = 9;", "let mut rem: u16 = 8;",
     "s22.invariant_entry.3"),
    ("numeric_frame", "write_int_word", "out[42] = 0;", "out[42] = 1;", "s33.postcondition.4"),
]

CONSENSUS = [
    ("genesis_consensus", "unit", "if c.end - c.at < 4 {", "if c.end - c.at < 3 {",
     "s9.spec_wf.2", "s12.bounds.1", "s30.postcondition.1"),
    ("genesis_consensus", "skip_value", "if remaining == 0 {\n        return false;",
     "if remaining == 0 {\n        return true;", "s5.postcondition.2", "s5.postcondition.3"),
    ("genesis_consensus", "clock_and_transport", "\n    cadence != 0", "\n    cadence == 0",
     "s35.postcondition.1"),
    ("transfer_input", "next_box", "batch.cursor.start = r.at;", "batch.cursor.start = wrapped.start;",
     "s31.postcondition.1"),
    ("transfer_input", "valid_definition", "id[6] >> 4 == 4", "id[6] >> 4 == 7", "s11.postcondition.1"),
    ("epoch_boundary", "authenticated_body", "span.start + 221", "span.start + 220", "s58.postcondition.1"),
    ("sumeragi", "read_roster", "width != GLOBAL_KEY_BYTES", "width != 47",
     "s47.invariant_preserved.3"),
    ("qc_wire", "decode", "end - start < 96", "end - start < 95", "s79.postcondition.1"),
    ("da_manifest", "geometry", "layout.max_chunks > 1024", "layout.max_chunks > 1025",
     "s104.postcondition.1"),
]

READERS = [
    ("secp256k1", "multiply_digit", "+ (carry as u64)", "+ (digit as u64)", "s7.postcondition.1"),
    ("sm2_verify", "multiply_digit", "+ (carry as u64)", "+ (digit as u64)", "s7.postcondition.1"),
    ("sm3", "update_range", "ctx.bytes = total;", "ctx.bytes = n;",
     "s49.postcondition.2", "s49.postcondition.4"),
    ("bech32_checksum", "write_checksum", "tail[i] & 31", "tail[i] & 63", "s10.bounds.1"),
    ("i105_account", "sentinel", "return 3;", "return 2;", "s30.postcondition.2"),
    ("httparse", "chunk_size", "used > 16", "used > 17",
     "s25.overflow.1", "s32.postcondition.2"),
]

PEER = [
    ("profile_identity", "empty_profiles", "count: 0", "count: 1", "s2.postcondition.1"),
    ("delegation", "preface", "out[4] = 5;", "out[4] = 4;", "s37.postcondition.1"),
    ("credit_record", "authority", "sender[i] != receiver[i]", "sender[i] == receiver[i]",
     "s11.invariant_preserved.2"),
    ("credit_record", "authority", "if used > out.len()", "if used >= out.len()", "s8.postcondition.1"),
    ("credit_record", "encode", "first == Some(88usize)", "first == Some(87usize)", "s62.postcondition.1"),
    ("credit_record", "write_peer", "13 + 2 * i", "14 + 2 * i", "s35.bounds.1"),
    ("receive_credit", "class_fits", "maximum <= 2147483643", "maximum <= 2147483644", "s26.postcondition.1"),
]

DIGESTS = [
    ("iroha_hash", "mark", "* 2 + 1", "* 2 + 0", "s3.postcondition.1"),
    ("keccak", "p1600", "rounds > 24", "rounds >= 24", "s2.postcondition.1"),
    ("sha3", "rate", "Shake128 => 168", "Shake128 => 167", "s6.postcondition.1"),
    ("sha3", "read", "stream.rate > 200", "stream.rate > 201", "s33.bounds.1"),
    ("hex", "nibble", "c <= 57 {", "c <= 58 {", "s8.postcondition.1"),
    ("iroha_merkle", "append", "let next = tree.count + 1;", "let next = tree.count + 2;",
     "s12.overflow.1", "s47.postcondition.1"),
    ("sm4_gcm", "valid_lengths", "data <= 68719476704", "data <= 68719476705", "s6.postcondition.1"),
    ("sm4_gcm", "verify_tag", "start, 16))", "start, 15))", "s12.postcondition.2"),
    ("sm4_ccm", "start", "tag_len < 4", "tag_len < 6", "s20.postcondition.1"),
    ("sm4_ccm", "start", "length = length >> 8;", "length = length >> 7;", "s55.invariant_preserved.2"),
    ("sm4_ccm", "aad_prefix", "length < 0xff00", "length <= 0xff00",
     "s9.postcondition.2", "s9.postcondition.3"),
    ("sm4_ccm", "aad_prefix", "prefix[1] = 254;", "prefix[1] = 255;", "s31.postcondition.3"),
    ("sm4_ccm", "aad_prefix", "length >> 56", "length >> 48", "s65.postcondition.3"),
    ("sm4_ccm", "verify_tag", "cipher.tag_len < 4", "cipher.tag_len < 2",
     "s30.postcondition.1", "s30.postcondition.2"),
    ("sm4_ccm", "verify_tag", "&wire, start, cipher.tag_len))", "&wire, 0, cipher.tag_len))", "s30.postcondition.2"),
]

PRIMITIVES = [
    ("soranet_kem", "canonical", "end - i < 3", "end - i < 2", "s20.bounds.1"),
    ("argon2id", "write_word", "8 * i", "10 * i", "s7.shift.1"),
    ("chacha20", "xor_prefix", "(used - 1) / 64", "(used - 1) / 63", "s20.postcondition.1"),
    ("poly1305", "update", "state.buffered = 0;", "state.buffered = 1;", "s10.invariant_preserved.3"),
    ("polynomial_encoding", "fits", "width <= 16 && offset <= capacity", "width <= 17 && offset <= capacity",
     "s16.postcondition.1"),
    ("mlkem768", "store", "256 * row + i", "257 * row + i", "s5.bounds.1"),
    ("mldsa65", "decode_z", "48 + 640 * row", "48 + 660 * row",
     "s7.bounds.1", "s11.bounds.1", "s17.bounds.1", "s29.bounds.1", "s35.bounds.1"),
]

ENVELOPE_TEST = "challenged_envelope_binds_height_network_and_nonce"
ROW_TEST = "canonical_lookup_refuses_invalid_selector_without_changes"
POST_TEST = "signed_post_uses_urlsafe_nonce_and_the_supplied_body_digest"
# These assertions already existed upstream. Two moved past new proof steps.
BITMAP_TEST = "bitmap_width_spare_bits_and_exact_count"
QC_TEST = "qc_requires_independent_height_epoch_and_instance"
TIMEOUT_TEST = "timeout_order_bounds_and_absent_high_qc"
MAXIMUM_TEST = "timeout_binds_the_maximum_reported_prepare"
DECIMAL_TEST = "typed_scalars_preserve_json_boundaries"
SKIP_TEST = "scope_extension_skips_one_complete_json_value"
ELECTION_TEST = "election_distinguishes_basic_policy_from_the_active_global_election"
STREAM_TEST = "unwraps_only_one_compact_block_and_preserves_refused_input"

COMMITTEE = [
    ("sumeragi", BITMAP_TEST, "!zero && last && !overflow", "!zero && !last && !overflow", "s50.assert.1"),
    ("sumeragi", QC_TEST, "!digest && !instance;", "!digest && instance;", "s43.assert.1"),
    ("sumeragi", TIMEOUT_TEST, "&& !f && !g;", "&& !f && g;", "s35.assert.1"),
    ("sumeragi", TIMEOUT_TEST, "!missing && zero && !spurious", "!missing && !zero && !spurious", "s49.assert.1"),
    ("sumeragi", MAXIMUM_TEST, "!excess && !stale", "!excess && stale", "s38.assert.1"),
    ("genesis_consensus", DECIMAL_TEST, "n == u64::MAX", "n != u64::MAX", "s14.assert.1"),
    ("genesis_consensus", DECIMAL_TEST, "decimal(&overflow, &mut j);\n    assert !j.ok;",
     "decimal(&overflow, &mut j);\n    assert j.ok;", "s21.assert.1"),
    ("genesis_consensus", DECIMAL_TEST, "string(&bad, &mut j);\n    assert !j.ok;",
     "string(&bad, &mut j);\n    assert j.ok;", "s28.assert.1"),
    ("genesis_consensus", SKIP_TEST, "assert !refused;", "assert refused;", "s12.assert.1"),
    ("genesis_consensus", ELECTION_TEST, "basic && !short", "basic && short", "s24.assert.1"),
    ("stream_block", STREAM_TEST, "corrupt == None", "corrupt != None", "s15.assert.1"),
    ("stream_block", STREAM_TEST, "short == None", "short != None", "s18.assert.1"),
    ("stream_block", STREAM_TEST, "extra == None", "extra != None", "s21.assert.1"),
    ("stream_block", STREAM_TEST, "untyped == None", "untyped != None", "s29.assert.1"),
    ("stream_block", STREAM_TEST, "message[48] == 40", "message[48] != 40", "s35.assert.1"),
    ("stream_block", STREAM_TEST, "again == None", "again != None", "s38.assert.1"),
    ("compact_record", "field", "payload::read_field(&data, r.at, r.end, Layout::Compact)",
     "payload::read_field(&data, r.at, r.end, Layout::Fixed)", "s9.postcondition.5"),
    ("compact_record", "compact_frame", "header[i] = data[span.start + i];",
     "header[i] = data[span.start + 1];", "s21.invariant_preserved.1"),
    ("stream_block", "canonical", "message[0] = 1;", "message[0] = 2;", "s76.invariant_entry.2"),
    ("genesis_consensus", "digit", "return b - 55;", "return b - 54;", "s15.postcondition.1"),
    ("genesis_consensus", "unit", "n = n * 16 + (b as u32);", "n = n * 15 + (b as u32);",
     "s9.invariant_preserved.8"),
    ("genesis_consensus", "decimal", "n = n * 10 + v;", "n = n * 9 + v;", "s3.invariant_preserved.4"),
    ("genesis_consensus", "valid_election", "if p.evidence_horizon_blocks + p.slashing_delay_blocks > p.epoch_length_blocks * 3",
     "if p.evidence_horizon_blocks + p.slashing_delay_blocks >= p.epoch_length_blocks * 3", "s84.postcondition.1"),
    ("genesis_consensus", "skip_value", "let close = if b == 123 { 125u8 } else { 93u8 };",
     "let close = if b == 123 { 125u8 } else { 92u8 };", "s61.precondition.2"),
    ("sumeragi", "qc_shape", "qc.context == authority.expected", "qc.context != authority.expected",
     "s13.postcondition.1", "s13.postcondition.2"),
    ("sumeragi", "timeout_shape", "if reported > view {", "if reported >= view {",
     "s63.postcondition.7"),
    ("sumeragi", "timeout_shape", "if reported > old_view", "if reported < old_view",
     "s30.invariant_preserved.4"),
    ("sumeragi", "timeout_shape", "signers[i - 1] >= signers[i]", "signers[i - 1] > signers[i]",
     "s30.invariant_preserved.2"),
    ("sumeragi", "timeout_shape", "qc.kind == VoteKind::Prepare", "qc.kind == VoteKind::Commit",
     "s112.postcondition.4", "s112.postcondition.7"),
    ("fee_receipt", "present", "receipt.end - receipt.start > 16384 - 40",
     "receipt.end - receipt.start > 16384 - 39", "s23.assert.1"),
]

# Check the original gaps before applying any edit to a partially proved test.
PARTIAL = {
    f"rs16::{FLAGS_TEST}": ("s13.assert.1", "s18.assert.1", "s23.assert.1"),
    f"genesis_consensus::{DECIMAL_TEST}": ("s8.assert.1",),
    f"genesis_consensus::{SKIP_TEST}": ("s5.assert.1",),
    f"stream_block::{STREAM_TEST}": ("s34.assert.1",),
    f"state_rows_query::{ROW_TEST}": ("s13.assert.1",),
    f"canonical_get::{POST_TEST}": ("s15.assert.1", "s32.assert.1"),
    f"resource_names::{ENVELOPE_TEST}": tuple(f"s{n}.assert.1" for n in (60, 68, 71, 77, 82, 115, 120, 140)),
}
# These contradicted assertions make a later byte loop or block read
# unreachable. Earlier gaps must still be reported in the changed item.
REVERSED_ASSERTIONS = {
    *(f"stream_block::{STREAM_TEST}#s{n}.assert.1" for n in (15, 18, 21, 29)),
    f"state_rows_query::{ROW_TEST}#s9.assert.1",
    f"canonical_get::{POST_TEST}#s11.assert.1",
    f"canonical_get::{POST_TEST}#s27.assert.1",
}

WIRE = [
    ("transfer_input", "full_amount", "scale > 28", "scale > 29", "s101.postcondition.1"),
    ("transfer_input", "small_integral", "data[i + 5] < 128", "data[i + 5] < 127", "s63.postcondition.1"),
    ("transfer_input", "empty_fee", "data[i + 14] == 1", "data[i + 14] == 2", "s75.postcondition.1"),
    ("chain_id", "header_width", "n < 127 {", "n < 126 {", "s8.postcondition.2"),
    ("canonical_get", "append_decimal", "digits < 20", "digits < 21", "s4.invariant_preserved.1"),
    ("canonical_get", "signed_message", "&blank, 2);", "&blank, 1);", "s77.postcondition.1", "s77.postcondition.6"),
    ("canonical_get", "signed_message", "c <= 122)) {", "c <= 123)) {", "s24.invariant_preserved.2"),
    ("canonical_get", "auth_headers", "c >= 97 && c <= 102)", "c >= 97 && c <= 103)", "s31.invariant_preserved.2"),
    ("canonical_get", "write_headers", "&nonce_text, 64);", "&nonce_text, 63);", "s30.postcondition.1", "s30.postcondition.4"),
    ("canonical_get", "refused_request_and_header_inputs", "short == None", "short != None", "s20.assert.1"),
    ("resource_names", "octet", "\n    if at < join { first[at]", "\n    if at <= join { first[at]",
     "s2.bounds.1", "s7.postcondition.1"),
    ("resource_names", "copy_range", "octet(&first, &tail, join, i)", "octet(&first, &tail, join, 0)",
     "s26.invariant_preserved.2", "s26.invariant_preserved.3"),
    ("resource_names", "copy_range", "offset > out.len()", "offset >= out.len()", "s24.postcondition.1"),
    ("resource_names", "frame_world_split", "33554432 - at", "33554431 - at", "s16.postcondition.1"),
    ("resource_names", "frame_world_split", "&mut out, at);", "&mut out, 0);", "s32.postcondition.2"),
    ("resource_names", "standalone_world_requires_sufficient_output_and_an_in_bounds_field",
     "short == None", "short != None", "s11.assert.1"),
    ("resource_names", ENVELOPE_TEST, "invariant join <= j", "invariant 0 <= j", "s105.overflow.1"),
    ("resource_names", ENVELOPE_TEST, "short_tail == None", "short_tail != None", "s130.assert.1"),
    ("signed_payload", "compact_signature_requires_exact_sequence", "i += 2;", "i += 4;",
     "s8.invariant_preserved.1", "s8.invariant_preserved.5"),
    ("signed_payload", "compact_signature_requires_exact_sequence",
     "ok == Some([0u8; 64])", "ok == Some([1u8; 64])", "s34.assert.1"),
    ("signed_payload", "has_signature_header", "data[2] == 64", "data[2] == 63", "s62.postcondition.1"),
    ("signed_payload", "decode_signature", "if data[10 + 2 * i] != 1", "if data[10 + 2 * i] != 2",
     "s7.invariant_preserved.2", "s17.postcondition.3"),
    ("signed_payload", "decode_signature", "sig[i] = data[11 + 2 * i];", "sig[i] = data[10 + 2 * i];",
     "s7.invariant_preserved.3"),
    ("transaction", "nonce_word", "data[at + 3] as u64 * 16777216", "data[at + 3] as u64 * 16777215",
     "s39.postcondition.1"),
    ("signed_payload", "start", "failed: false,", "failed: true,", "s4.postcondition.2"),
    ("transaction", "nonce", "if t.nonce_or_zero == 0", "if t.nonce_or_zero == 1", "s6.postcondition.1"),
    PEER_BYTE,
    ("proof_attachment", "blob", "end: s.end", "end: s.start", "s22.postcondition.1"),
    ("ed25519_dalek", "verify_prime_order_range", "start > end", "start < end",
     "s21.precondition.1", "s27.postcondition.1"),
]

REQUESTS = [
    ("httparse", "header_end", "while i <= used - 4", "while i < used - 4", "s51.postcondition.2"),
    ("httparse", "header_end", "if data[i] == 13 && data[i + 1] == 10", "if data[i] == 12 && data[i + 1] == 10",
     "s42.precondition.2", "s45.postcondition.3", "s46.precondition.3"),
    ("state_rows_query", "selection", "2 * key_len > out.len()", "2 * key_len >= out.len()", "s34.postcondition.1"),
    ("state_rows_query", "valid_name", "c <= 90", "c <= 91", "s1.invariant_preserved.2"),
    ("state_rows_query", ROW_TEST, "encoded == Some(len)", "encoded != Some(len)", "s9.assert.1"),
    ("state_rows_query", ROW_TEST, "invalid == None", "invalid != None", "s34.assert.1"),
    ("canonical_get", POST_TEST, "count == Some(msg_len)", "count != Some(msg_len)", "s11.assert.1"),
    ("canonical_get", POST_TEST, "written == Some(header_len)", "written != Some(header_len)", "s27.assert.1"),
    ("torii_http", "block_subscription", "height >> ((8 * i) as u32)", "height >> ((7 * i) as u32)",
     "s9.invariant_preserved.3"),
    ("torii_http", "block_subscription", "0x6eaad65d84da50cau64", "0x6eaad65d84da50cbu64", "s28.assert.1"),
    ("torii_http", "subscription_uses_the_stock_frame_and_rejects_zero_height",
     "assert n == Some(49) && out == original;", "assert n == Some(49) && out != original;", "s21.assert.1"),
    *(case for case in WIRE if case[0] == "canonical_get"),
    *(case for case in FRAMING if case[0] == "httparse"),
    *(case for case in SELECTORS if case[0] == "state_rows_query"),
]

GENESIS = [
    ("genesis_roster", "compare_key", "r.keys[48 * at + i]", "r.keys[49 * at + i]", "s5.bounds.1"),
    ("genesis_epoch", "generation", "roster.keys[i * 48 + j]", "roster.keys[i * 49 + j]", "s25.bounds.1"),
    ("genesis_fees", "take", "r.end > d.len()", "r.end < d.len()", "s25.bounds.1", "s39.postcondition.2"),
]

INTERFACES = [
    ("torii_http", "discard", "stream.next = 0;", "stream.next = 1;",
     "s5.postcondition.1", "s9.postcondition.1"),
    ("query_envelope", "encode", "query.len() > 145", "query.len() > 146", "s107.postcondition.1"),
    ("hex", "encoded_digit", "offset % 2 == 0", "offset % 2 == 1", "s18.postcondition.1"),
    ("ed25519_dalek", "verify_prime_order_range", "start > end", "start < end",
     "s21.precondition.1", "s27.postcondition.1"),
    ("ed25519", "from_slice", "bytes.len() != 64", "bytes.len() == 64",
     "s4.postcondition.1", "s5.precondition.1", "s7.postcondition.1"),
    ("sm3", "digest", "requires data.len() <= 2305843009213693951", "requires data.len() <= 2305843009213693952",
     "s4.assert.1"),
]

BYTE_PRIMITIVES = [
    ("subtle", "byte_equal", "nonzero ^ 1", "nonzero ^ 0", "s6.postcondition.1"),
    ("arrayvec", "try_push", "v.count >= v.capacity", "v.count > v.capacity",
     "s12.bounds.1", "s17.postcondition.1", "s17.postcondition.3"),
    ("polyval", "extract", "if at < 8", "if at < 7", "s10.postcondition.1"),
    ("ghash", "update_padded_range", "end > data.len()", "end >= data.len()", "s7.postcondition.1"),
    ("ctr32_be", "block_at", "initial[13] as u32", "initial[12] as u32",
     "s45.postcondition.2", "s45.postcondition.3", "s45.postcondition.4", "s45.postcondition.5"),
]

PACKAGES = {
    "stream_block": "iroha_data_model",
    "fee_receipt": "iroha_data_model",
    "block_entries": "iroha_data_model",
    "block_header": "iroha_data_model",
    "block_wire": "iroha_data_model",
    "arrayvec": "arrayvec",
    "ctr32_be": "ctr",
    "ed25519": "ed25519",
    "ghash": "ghash",
    "polyval": "polyval",
    "subtle": "subtle",
    "canonical_get": "iroha_torii_shared",
    "ed25519_dalek": "ed25519_dalek",
    "genesis_epoch": "iroha_genesis",
    "genesis_fees": "iroha_genesis",
    "genesis_roster": "iroha_genesis",
    "chain_id": "iroha_model_base",
    "peer_id": "iroha_model_base",
    "proof_attachment": "iroha_data_model",
    "resource_names": "iroha_torii_shared",
    "signed_payload": "iroha_data_model",
    "transaction": "iroha_data_model",
    "argon2id": "argon2",
    "chacha20": "chacha20",
    "hex": "hex",
    "iroha_hash": "iroha_crypto",
    "iroha_merkle": "iroha_crypto",
    "keccak": "keccak",
    "mldsa65": "ml_dsa",
    "mlkem768": "ml_kem",
    "poly1305": "poly1305",
    "polynomial_encoding": "module_lattice",
    "sha3": "sha3",
    "sm4_ccm": "iroha_crypto",
    "sm4_gcm": "iroha_crypto",
    "soranet_kem": "soranet_pq",
    "bech32_checksum": "bech32",
    "httparse": "httparse",
    "i105_account": "iroha_data_model",
    "secp256k1": "k256",
    "sm2_verify": "sm2",
    "sm3": "sm3",
    "version_wire": "iroha_version",
    "version_diagnostic": "iroha_version",
    "compact_record": "iroha_data_model",
    "certified_outputs": "iroha_data_model",
    "keyed_lookup": "iroha_data_model",
    "keyed_schema": "iroha_data_model",
    "genesis_consensus": "iroha_data_model",
    "transfer_input": "iroha_data_model",
    "epoch_boundary": "iroha_data_model",
    "sumeragi": "iroha_sumeragi",
    "qc_wire": "iroha_sumeragi",
    "da_manifest": "iroha_sumeragi",
    "numeric_frame": "iroha_primitives",
    "quantity": "iroha_primitives",
    "rs16": "iroha_primitives",
}


def mutate(body, module, item, before, after):
    if (module, item) != ("sm3", "digest"):
        return edit(body, item, before, after)
    # This control admits one additional byte in the public precondition.
    # Restrict the edit to the declaration, leaving the streaming API alone.
    head = "pub fn digest(data: &[u8]) -> [u8; 32]\n    "
    require(body.count(head + before + "\n") == 1, "Expected the one-shot SM3 length bound")
    return body.replace(head + before + "\n", head + after + "\n")


def reject_executable_roster(tool, work, name, env):
    """The roster in the successor counterexample must stay specification-only."""
    path = work / "iroha_data_model/src/epoch_boundary.mkt"
    body = path.read_text()
    guard = "    if incumbent.height > u64::MAX - 2 {"
    require(body.count(guard) == 1, "Review the successor entry guard")
    attempted = "    let unchecked = qc_wire::vacant(incumbent);"
    line = body[:body.index(guard)].count("\n") + 1
    path.write_text(body.replace(guard, attempted + "\n" + guard))
    try:
        proc = subprocess.run([tool, "--message-format", "json", "--package", work / name,
                               "prove", "--native-proofs", "--item", "epoch_boundary::successor"],
                              cwd=work, env=env, text=True, capture_output=True)
    finally:
        path.write_text(body)
        (work / name / "Kamotsu.lock").unlink(missing_ok=True)
    rows = [json.loads(s) for s in proc.stdout.splitlines() if s]
    errors = [row for row in rows if row.get("severity") == "error"]
    require(proc.returncode == 1 and len(errors) == 1 and errors[0]["code"] == "E0600"
            and errors[0]["location"]["file"] == "src/epoch_boundary.mkt"
            and errors[0]["location"]["line"] == line and "vacant" in errors[0]["message"],
            f"Expected E0600 at the executable roster call, got {errors}")
    print("E0600 rejected an executable call to qc_wire::vacant", flush=True)


def expected_open(original, call, suffixes):
    ids = [key for key in original if key.startswith(call + "#")]
    previous = [key for key in ids if not original[key]["replayed"]]
    require(ids and previous == [f"{call}#{s}" for s in PARTIAL.get(call, ())],
            f"Unexpected original open goals in {call}")
    reopened = [f"{call}#{s}" for s in suffixes]
    require(reopened and [key for key in ids if key in reopened and key not in previous] == reopened,
            f"Expected distinct, previously proved control goals in {call}")
    if len(reopened) == 1 and reopened[0] in REVERSED_ASSERTIONS:
        previous = [key for key in previous if ids.index(key) < ids.index(reopened[0])]
    expected = [key for key in ids if key in previous or key in reopened]
    return ids, reopened, expected


def run(tool, source, work, *, consensus=False, shared=False, streams=False, boundaries=False,
        interfaces=False, selectors=False, framing=False, requests=False, committee=False):
    name, _, tree, original = read_export(source)
    controls = CONFIGURATION if name == "iroha_config" else RECORDS
    if committee:
        require(name in ("iroha", "iroha_p2p"), "Expected a client or peer export")
        controls = COMMITTEE
    elif requests:
        require(name == "iroha", "Expected the client export")
        controls = REQUESTS
    elif framing:
        require(name == "iroha", "Expected a client export with httparse")
        controls = FRAMING
    elif consensus or shared or streams or boundaries or interfaces or selectors:
        require(name in ("iroha", "iroha_p2p"), "Expected a client or peer export")
        if selectors:
            controls = RELAY if name == "iroha_p2p" else SELECTORS
        elif interfaces:
            controls = BYTE_PRIMITIVES if name == "iroha_p2p" else INTERFACES
        elif boundaries:
            controls = GENESIS if name == "iroha_p2p" else WIRE
        elif streams:
            controls = PRIMITIVES if name == "iroha_p2p" else DIGESTS
        elif shared:
            controls = PEER if name == "iroha_p2p" else READERS
        else:
            controls = CONSENSUS
    for manifest in source.glob("*/Kamotsu.toml"):
        shutil.copytree(manifest.parent, work / manifest.parent.name,
                        ignore=shutil.ignore_patterns("Kamotsu.lock", "target"))
    require(inventory(work)[2] == tree, "Unexpected copy of the linked source")
    env = isolated_env(work)
    env.setdefault("KAMOTSU_JOBS", "2")
    if consensus:
        reject_executable_roster(tool, work, name, env)
    for module, item, before, after, *suffixes in controls:
        package = PACKAGES.get(module, name)
        suffix = ".spec.mkt" if (module, item) == ("sm3", "digest") else ".mkt"
        path = work / package / "src" / (module + suffix)
        body = path.read_text()
        call = f"{module}::{item}"
        ids, reopened, expected = expected_open(original, call, suffixes)
        path.write_text(mutate(body, module, item, before, after))
        try:
            proc = subprocess.run([tool, "--message-format", "json", "--package", work / name,
                                   "prove", "--native-proofs", "--item", call],
                                  cwd=work, env=env, text=True, capture_output=True)
        finally:
            path.write_text(body)
            (work / name / "Kamotsu.lock").unlink(missing_ok=True)
        rows = [json.loads(line) for line in proc.stdout.splitlines() if line]
        require(outcomes(rows, proc.returncode, expected) == ids, f"Changed inventory in {call}")
        require(all(row["class"] == original[row["id"]]["class"] for row in rows
                    if row["kind"] == "obligation"), f"Changed obligation class in {call}")
        print(f"Changing {before!r} reopened {', '.join(reopened)}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--committee", action="store_true",
                       help="check committee, genesis and streamed block edits in the client or peer")
    group.add_argument("--requests", action="store_true",
                       help="check client row selection, signed requests, subscriptions and HTTP framing")
    group.add_argument("--framing", action="store_true",
                       help="check block, peer ID, version and HTTP edits in the client")
    group.add_argument("--selectors", action="store_true",
                       help="check client signer, certificate and lookup edits or peer relay edits")
    group.add_argument("--interfaces", action="store_true",
                       help="check client request and digest edits or peer byte and field operations")
    group.add_argument("--boundaries", action="store_true",
                       help="check request, transaction and identifier edits in the client or genesis edits in the peer")
    group.add_argument("--streams", action="store_true",
                       help="check digest and encoding edits in the client or primitive edits in the peer")
    group.add_argument("--shared", action="store_true",
                       help="check arithmetic, checksum and HTTP edits in the client or credit and profile edits in the peer")
    group.add_argument("--consensus", action="store_true",
                       help="check consensus, genesis and transfer mutations in a client or peer export")
    parser.add_argument("--kamotsu", type=Path, default=HERE.parents[3] / "target/makoto/bin/kamotsu")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-reader-controls-") as tmp:
        run(args.kamotsu.resolve(), args.export.resolve(), Path(tmp).resolve(),
            committee=args.committee, consensus=args.consensus, shared=args.shared, streams=args.streams, boundaries=args.boundaries,
            interfaces=args.interfaces, selectors=args.selectors, framing=args.framing, requests=args.requests)


if __name__ == "__main__":
    main()
