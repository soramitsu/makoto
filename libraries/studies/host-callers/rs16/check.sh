#!/bin/sh
# Check the RS16 implementation and its public examples outside the linked trial.
#   check.sh KAMOTSU PROOFS EXPORT [--sanitize] [--controls]
# EXPORT is an export with --original that contains iroha_primitives, and PROOFS
# the program of ../../proofs.sh. The module without its six tests becomes a
# library of its own. Those tests have a separate inventory and remain visible
# in each complete host coverage report. --sanitize adds AddressSanitizer and
# ThreadSanitizer on Apple ARM64. --controls also makes the edits of
# controls.tsv, each of which must reopen exactly its goals, and changes a
# certificate. BIN selects the Makoto tools for the comparison (compare.sh).
set -eu
export LC_ALL=C
usage() { echo "usage: check.sh KAMOTSU PROOFS EXPORT [--sanitize] [--controls]" >&2; exit 2; }
[ "$#" -ge 3 ] || usage
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
tool=$(absolute "$1")
proofs=$(absolute "$2")
export=$(CDPATH='' cd "$3" && pwd -P)
shift 3
mode=--native
controls=
for option; do
    case $option in
        --sanitize) mode=--sanitize ;;
        --controls) controls=1 ;;
        *) usage ;;
    esac
done
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-rs16.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

source=$export/iroha_primitives
package=$tmp/rs16_trial
mkdir -p "$package/src"
cat > "$tmp/tests" <<'END'
reject_invalid_geometry
reject_inconsistent_codeword_or_padding
terminal_geometry_and_field_polynomial
rust_codeword_columns
selected_parity_and_systematic_columns_recover_the_rust_codeword
packed_four_two_recovers_and_checks_a_supplied_target
END
awk '/^#\[test\]$/ { test = 1 } !test { print } /^}$/ { test = 0 }' "$source/src/rs16.mkt" > "$package/src/rs16.mkt"
sed -n '/^#\[test\]$/{n;s/^fn \([a-z_0-9]*\)() {$/\1/p;}' "$source/src/rs16.mkt" | cmp -s - "$tmp/tests" ||
    { echo "check.sh: review the RS16 test inventory" >&2; exit 1; }
if grep -qF '#[test]' "$package/src/rs16.mkt" || [ "$(grep -c '^pub fn ' "$package/src/rs16.mkt")" != 7 ]; then
    echo "check.sh: review the RS16 implementation inventory" >&2
    exit 1
fi
cp "$here/Kamotsu.toml.in" "$package/Kamotsu.toml"
cp "$source/src/rs16.spec.mkt" "$package/src/"
sh "$here/../../qualify.sh" "$tool" "$proofs" "$package" 600 14 "$mode"
tree=$("$proofs" goals "$tmp/coverage.json" rs16_trial makoto-linear/4 | head -n 1)
[ "$tree" = sha256:e2c9f3086ed654f5419aebe28a6bab3399abea283d37d94334d3c1a213b055e4 ] || { echo "check.sh: other sources of the RS16 module, $tree" >&2; exit 1; }
sh "$here/compare.sh" "$package" "$source/conformance/rs16_vectors.txt"
if [ -n "$controls" ]; then
    sh "$here/../../controls.sh" "$tool" "$proofs" "$package" "$tmp/coverage.json" "$here/controls.tsv"
    sh "$here/../../zero.sh" "$tool" "$proofs" "$package" rs16::denominators#s23.bounds.1
fi
