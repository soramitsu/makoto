#!/bin/sh
# Run the BLS12-381 tests and compare the library with exact integers and the
# reference vectors.
#   sh compare.sh BLST
# BLST is the trial export with sha2 beside it. The seven original tests run
# first. The comparison uses a copy of the module with the accessors of
# access.mkt. BIN names the toolchain directory. CHECKED=1 checks the contracts
# while both run, which is slower. Two of SHA-2 get a bound below. Otherwise the
# copies have no contracts (../../plain.awk).
set -eu
export LC_ALL=C
[ "$#" = 1 ] || { echo "usage: compare.sh BLST" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../../.." && pwd -P)
bin=${BIN:-"$root/target/toolchain"}
compiler=$bin/makoto-seed
[ "${CHECKED:-0}" != 1 ] || compiler=$bin/makoto-checked
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-blst.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

# The assertions of each test
cat > "$tmp/inventory" <<'END'
frobenius_squared_cycles_and_conjugates_the_quadratic_extension 4
basic_field_arithmetic 2
malformed_or_empty_verification 1
hash_to_curve_consumes_only_the_initialized_prefix 2
grouped_verification_refuses_inconsistent_extents_before_pairing 1
public_key_admission_refuses_infinity_and_uncompressed_inputs 1
empty_roster_and_malformed_keys_cannot_verify 1
END
cp "$1/src/bls_min_pk.mkt" "$1/src/bls_min_pk.spec.mkt" "$1/../sha2/src/sha2.mkt" "$1/../sha2/src/sha2.spec.mkt" "$tmp/"
awk '/^#\[test\]$/ { getline; name = $2; sub(/\(.*/, "", name); test = 1; n = 0; next }
    test && /^}$/ { print name, n; test = 0 }
    test && /^    assert / { n++ }' "$tmp/bls_min_pk.mkt" | diff "$tmp/inventory" - >&2 ||
    { echo "compare.sh: review the BLS test inventory" >&2; exit 1; }
if [ "${CHECKED:-0}" != 1 ]; then
    for module in sha2 bls_min_pk; do
        awk -f "$here/../../plain.awk" "$tmp/$module.mkt" > "$tmp/plain"
        mv "$tmp/plain" "$tmp/$module.mkt"
    done
else
    # A model can recurse 1,024 times, and the one of update needs a step for
    # each byte. The longest message has 1,025 bytes, so the contract of update
    # skips a call with more than 1,000 bytes and its invariant the bytes after them.
    for file in sha2.mkt sha2.spec.mkt; do
        sed -e 's/^    ensures ctx == appended(/    ensures data.len() <= 1000 ==> ctx == appended(/' \
            -e 's/^        invariant (Sha256 { state: state, block: block,/        invariant i <= 1000 ==> (Sha256 { state: state, block: block,/' \
            "$tmp/$file" > "$tmp/bounded"
        [ "$(grep -cF ' <= 1000 ==> ' "$tmp/bounded")" = 1 ] || { echo "compare.sh: review the SHA-2 contracts" >&2; exit 1; }
        mv "$tmp/bounded" "$tmp/$file"
    done
fi
cat "$here/access.mkt" >> "$tmp/bls_min_pk.mkt"
sh "$root/toolchain/build-tool.sh" "$compiler" "$here/compare.mkt" "$tmp/compare" --tests "$tmp/tests" \
    --std "bytes hex mt19937 sha256 json json_text fs file_args" -- "$here/reference" "$tmp/sha2" "$tmp/bls_min_pk"
"$tmp/tests"
echo "All 7 BLS test bodies passed (12 runtime conditions)"
"$tmp/compare" "$here/fixtures.json"
