#!/bin/sh
# Release the modules of one comparison in a library of their own.
#   release.sh NAME KAMOTSU PROOFS EXPORT [--native|--sanitize]
# EXPORT is a complete client or peer export made with --original, the client
# export for rows. PROOFS is the program of ../../proofs.sh. NAME is one of
#   wire          the signature and nonce readers and those they replaced
#   rows          both single State row selectors
#   version       iroha_version with its dependencies
#   signers       the signer functions of the committee
#   certificates  the same with the certificate and timeout checks
# --native also runs the cases as native code, and --sanitize adds
# AddressSanitizer and ThreadSanitizer on Apple ARM64. The verifier must also
# refuse zero weights for one bounds goal.
set -eu
export LC_ALL=C
usage() { echo "usage: release.sh NAME KAMOTSU PROOFS EXPORT [--native|--sanitize]" >&2; exit 2; }
if [ "$#" != 4 ] && [ "$#" != 5 ]; then usage; fi
case ${5:-} in ''|--native|--sanitize) ;; *) usage ;; esac
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
name=$1
tool=$(absolute "$2")
proofs=$(absolute "$3")
export=$(CDPATH='' cd "$4" && pwd -P)
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-release.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

# manifest PACKAGE MODULES  Start a package with these modules.
manifest() {
    package=$tmp/$1
    out=$package/src
    mkdir -p "$out"
    cat > "$package/Kamotsu.toml" <<END
[package]
name = "$1"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = [$2]
END
}

# packages NAME...  Copy packages of the export without their builds.
packages() {
    for part; do
        (cd "$export" && tar -cf - --exclude "$part/target" --exclude "$part/Kamotsu.lock" "$part") > "$tmp/package.tar"
        tar -xf "$tmp/package.tar" -C "$tmp"
        rm "$tmp/package.tar"
    done
}

# section FILE START [STOP]  Print the lines from START up to STOP, or to the
# end of the file. START begins a single line and STOP a later one. An attribute
# belongs to the line after it. An empty START is the start of the file.
section() {
    START=$2 STOP=${3-} awk '
        BEGIN { start = ENVIRON["START"]; stop = ENVIRON["STOP"]; on = start == ""; begun = on }
        /^#\[/ { held = held $0 "\n"; next }
        start != "" && index($0, start) == 1 { if (begun) bad = 1; on = begun = 1 }
        stop != "" && index($0, stop) == 1 { if (!begun) bad = 1; on = 0; ended = 1 }
        on { printf "%s%s\n", held, $0 }
        { held = "" }
        END { exit bad || !begun || (stop != "" && !ended) }
    ' "$1" || { echo "release.sh: review the section $2 of $1" >&2; exit 1; }
}

# examples FILE NAME  Print the positive and the negative example of a function.
examples() {
    grep "^example $2(" "$1" > "$tmp/examples" || :
    [ "$(($(wc -l < "$tmp/examples")))" = 2 ] || { echo "release.sh: review the examples of $2" >&2; exit 1; }
    cat "$tmp/examples"
}

# The end of a file without its empty lines.
trimmed() { text=$(cat); printf '%s\n' "$text"; }

wire() {
    manifest wire '"signed_payload", "transaction"'
    printf '\n[dependencies]\nnorito = { path = "../norito" }\n' >> "$package/Kamotsu.toml"
    packages norito sha2 simdutf8
    from=$export/iroha_data_model/src
    {
        printf 'use payload::Layout;\n\n'
        section "$here/wire_prior.mkt" 'pub fn decode_signature(' 'pub fn optional_nonzero(' | sed '1s/pub fn decode_signature/fn original/'
        section "$from/signed_payload.mkt" '// The only canonical compact representation' 'pub fn verify'
        section "$from/signed_payload.mkt" 'fn compact_signature_requires_exact_sequence()'
        for pair in current:decode_signature prior:original; do
            printf '\npub fn %s(data: &[u8]) -> Option<[u8; 64]> {\n    %s(&data)\n}\n' "${pair%:*}" "${pair#*:}"
        done
    } > "$out/signed_payload.mkt"
    {
        section "$from/signed_payload.spec.mkt" '// A compact field contains' '/// Check the compact TransactionSignature' | trimmed
        for item in current prior; do
            printf '\npub fn %s(data: &[u8]) -> Option<[u8; 64]>\n    ensures data.len() == 0 ==> result == None;\n' "$item"
            printf 'example %s([]) == None;\nexample %s([]) != Some([0u8; 64]);\n' "$item" "$item"
        done
    } > "$out/signed_payload.spec.mkt"
    cp "$from/signed_payload.proof.mkt" "$out/"
    {
        printf 'use payload::Layout;\n\n'
        section "$here/wire_prior.mkt" 'pub fn optional_nonzero(' | sed '1s/pub fn optional_nonzero/fn original/'
        echo
        section "$from/transaction.mkt" '// A present nonce' 'fn timing_fields'
        section "$from/transaction.mkt" 'fn option_boundaries()' 'fn field_count_and_frame_identity()' | trimmed
        for pair in current:optional_nonzero prior:original; do
            printf '\npub fn %s(data: &[u8], start: usize, end: usize, tag: u8, width: usize) -> Option<u64> {\n' "${pair%:*}"
            printf '    let layout = if tag == 0 { Layout::Fixed } else if tag == 1 { Layout::Compact } else { Layout::Dense };\n'
            printf '    %s(&data, start, end, layout, width)\n}\n' "${pair#*:}"
        done
    } > "$out/transaction.mkt"
    for item in current prior; do
        printf 'pub fn %s(data: &[u8], start: usize, end: usize, tag: u8, width: usize) -> Option<u64>\n' "$item"
        printf '    ensures data.len() == 0 ==> result == None;\n'
        printf 'example %s([], 0, 0, 1, 4) == None;\nexample %s([], 0, 0, 1, 4) != Some(0);\n\n' "$item" "$item"
    done | trimmed > "$out/transaction.spec.mkt"
}

# Neither selector calls the host. Both use the row writer of the export.
rows() {
    manifest rows '"keyed_lookup", "state_rows_query", "prior"'
    from=$export/iroha_data_model/src
    {
        section "$export/norito/src/payload.spec.mkt" 'pub struct Span {' | sed '/^}$/q'
        section "$from/keyed_lookup.spec.mkt" 'pub struct Requests' '/// Up to 32 authenticated'
        section "$from/keyed_lookup.spec.mkt" 'spec fn table_byte' 'example profile_id()'
        section "$from/keyed_lookup.spec.mkt" 'const EMPTY_REQUEST:' 'const EMPTY_CUT:'
        examples "$from/keyed_lookup.spec.mkt" valid_requests
    } > "$out/keyed_lookup.spec.mkt"
    {
        section "$from/keyed_lookup.mkt" 'fn less(' 'fn selected('
        section "$from/keyed_lookup.mkt" '// Both validation' 'fn rows_field('
    } > "$out/keyed_lookup.mkt"
    from=$export/iroha/src
    {
        section "$from/state_rows_query.mkt" '' '// The checked runtime'
        section "$from/state_rows_query.mkt" 'pub fn selection_batch(' 'fn prepare_batch('
    } > "$out/state_rows_query.mkt"
    {
        section "$from/state_rows_query.spec.mkt" '' '/// Send a signed lookup'
        section "$from/state_rows_query.spec.mkt" '/// Encode a canonical' '/// Send one bounded'
        section "$from/state_rows_query.spec.mkt" 'const ONE_ROW:' 'example selection('
        examples "$from/state_rows_query.spec.mkt" selection
        examples "$from/state_rows_query.spec.mkt" selection_batch
    } > "$out/state_rows_query.spec.mkt"
    cp "$from/state_rows_query.proof.mkt" "$out/"
    { section "$here/rows_prior.mkt" 'fn copy_part('; echo; } > "$out/prior.mkt"
    {
        # The contract of the earlier trial, with the bound on the length.
        cat <<'END'
/// Encode a stock single-position State lookup. An empty bare key selects a cell.
pub fn selection(
    table: &[u8],
    table_len: usize,
    key: &[u8],
    key_len: usize,
    out: &mut [u8],
) -> Option<usize>
    ensures match result {
        Some(n) => n <= out.len() && n <= 65536,
        None => out == old(out),
    };
END
        examples "$from/state_rows_query.spec.mkt" selection
    } > "$out/prior.spec.mkt"
}

version() {
    packages norito sha2 simdutf8 iroha_version
    package=$tmp/iroha_version
    sed 's/^makoto = "0\.1\.0"$/makoto = "0.2.0"\
proof_profile = "makoto-linear\/4"/' "$export/iroha_version/Kamotsu.toml" > "$package/Kamotsu.toml"
}

# signers [CERTIFICATES]  No roster parser or authority constructor is exported.
signers() {
    manifest iroha_sumeragi '"sumeragi"'
    body=$export/iroha_sumeragi/src/sumeragi.mkt
    spec=$export/iroha_sumeragi/src/sumeragi.spec.mkt
    {
        section "$body" '' 'fn precedes'
        section "$body" 'pub fn signer_bit' 'pub fn global_authority_prefix'
        if [ -n "${1-}" ]; then
            section "$body" 'pub fn exact_signers(' 'fn canonical_keys_and_production_width'
            section "$body" 'fn bitmap_width_spare_bits' 'fn bounded_roster_and_bitmap'
        else
            section "$body" 'pub fn exact_signers(' 'pub fn qc_shape'
            section "$body" 'fn committee_arithmetic_and_global_policy' 'fn test_context'
        fi
    } > "$out/sumeragi.mkt"
    if [ -n "${1-}" ]; then
        section "$spec" '' '/// Check the canonical'
        section "$spec" '// After scanning' '/// Check a canonical global roster'
        section "$spec" '/// Enforce the same' 'example seats(SAMPLE_FOUR) =='
        section "$spec" 'example exact_signers(4, [7])'
        cp "$export/iroha_sumeragi/src/sumeragi.proof.mkt" "$out/"
    else
        section "$spec" '/// Core arithmetic' '/// Check the canonical'
        section "$spec" '// After scanning' '/// Check context'
        section "$spec" '/// Enforce the same' 'const SAMPLE_CONTEXT'
        section "$spec" 'example fault_threshold(31)' 'example seats(SAMPLE_FOUR) =='
        section "$spec" 'example exact_signers(4, [7])' 'example qc_shape(SAMPLE_FOUR, SAMPLE_COMMIT, [7], [0u8; 96])'
    fi > "$out/sumeragi.spec.mkt"
}

# The numbers of goals and cases, a goal with weights and the source digest.
case $name in
    wire) wire; goals=3009 cases=215 goal=transaction::nonce_word#s30.bounds.1
        want=6c5f0c96128ef5319645ac4676f63d58b490ed874aa744a3fe2284307ec3ee11 ;;
    rows) rows; goals=263 cases=8 goal=state_rows_query::write_row#s22.bounds.1
        want=c9f9b6eefafa7cca23f54e2c67f1f57cdfb74c335d11fc2f8f36a935d24a0116 ;;
    version) version; goals=3128 cases=226 goal=version_diagnostic::read_unsupported#s50.bounds.1
        want=b4de62c0a14c009ac4742026596eb07c222f8cb374b34addf3ff6f4b2edece98 ;;
    signers) signers; goals=148 cases=13 goal=sumeragi::exact_signers_prefix#s35.bounds.1
        want=b3acd544d4046dcbabc869e720f77460e8821c8b5d1cb263abf6fedc4971aa18 ;;
    certificates) signers 1; goals=328 cases=21 goal=sumeragi::exact_signers_prefix#s35.bounds.1
        want=8813176c30f15f964efc6744631ca278b02106ddced52d38ca87856bcab15736 ;;
    *) usage ;;
esac
sh "$here/../../qualify.sh" "$tool" "$proofs" "$package" "$goals" "$cases" ${5:+"$5"}
tree=$("$proofs" goals "$tmp/coverage.json" "${package##*/}" makoto-linear/4 | head -n 1)
[ "$tree" = "sha256:$want" ] || { echo "release.sh: other sources of $name, $tree" >&2; exit 1; }
sh "$here/../../zero.sh" "$tool" "$proofs" "$package" "$goal"
