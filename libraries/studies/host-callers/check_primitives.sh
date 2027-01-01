#!/bin/sh
# Run all numeric, quantity and RS16 tests of an export as native code.
#   check_primitives.sh PROOFS EXPORT
# EXPORT contains iroha_primitives and its dependencies, and PROOFS is the
# program of ../proofs.sh. The tests run with every contract checked. Then each
# of three changed expectations must stop the test that contains it. BIN
# selects the Makoto tools (target/toolchain).
set -eu
export LC_ALL=C
[ "$#" = 2 ] || { echo "usage: check_primitives.sh PROOFS EXPORT" >&2; exit 2; }
case $1 in /*) proofs=$1 ;; *) proofs=$PWD/$1 ;; esac
export=$(CDPATH='' cd "$2" && pwd -P)
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
BIN=${BIN:-"$here/../../../target/toolchain"}
export BIN
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-primitives.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

mkdir "$tmp/work"
for part in iroha_primitives norito sha2 simdutf8 num_bigint; do
    mkdir "$tmp/work/$part"
    cp "$export/$part/Kamotsu.toml" "$tmp/work/$part/"
    cp -R "$export/$part/src" "$tmp/work/$part/"
done
lock=$("$BIN/makoto-package" lock "$tmp/work/iroha_primitives" | shasum -a 256)
if [ "${lock%% *}" != e1d8bdf5b131eb8ac16a41ae5dcd9828dcf890a96a995b592fe53b4e166c28a7 ]; then
    echo "check_primitives.sh: other sources of iroha_primitives, ${lock%% *}" >&2
    exit 1
fi
source=$tmp/work/iroha_primitives/src
tests=$(cat "$source/rs16.mkt" "$source/numeric_frame.mkt" "$source/quantity.mkt" | grep -c '^#\[test\]')
[ "$tests" = 14 ] || { echo "check_primitives.sh: $tests tests in place of 14" >&2; exit 1; }
TESTS=1 sh "$here/diagnostics/build.sh" primitives "$tmp/work" "$tmp/program"
"$tmp/program" > "$tmp/output" || { cat "$tmp/output" >&2; echo "check_primitives.sh: a test failed" >&2; exit 1; }
cat "$tmp/program.tests"

# changed MODULE TEST BEFORE AFTER
changed() {
    cp "$source/$1.mkt" "$tmp/original"
    "$proofs" edit "$tmp/original" "$2" "$3" "$4" > "$source/$1.mkt"
    TESTS=1 sh "$here/diagnostics/build.sh" primitives "$tmp/work" "$tmp/program"
    cp "$tmp/original" "$source/$1.mkt"
    status=0
    "$tmp/program" > "$tmp/output" 2>&1 || status=$?
    if [ "$status" != 101 ] || ! grep -qxF 'Makoto runtime check failed' "$tmp/output"; then
        echo "check_primitives.sh: $1::$2 accepted $4" >&2
        exit 1
    fi
}
changed rs16 terminal_geometry_and_field_polynomial 'doubled == 0x100b' 'doubled == 0x100a'
changed numeric_frame nominal_types_and_negative_decimal_canonicality 'first == Some(46)' 'first == Some(45)'
changed quantity bare_monetary_wire_for_zero_and_signed_mantissa_boundary 'bytes[5] == 128' 'bytes[5] == 129'
echo "All $tests tests of the arithmetic modules passed. Three changed expectations were refused."
