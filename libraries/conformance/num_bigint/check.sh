#!/bin/sh
# Check signed lengths with the full 0.2 slice domain enabled.
#   check.sh KAMOTSU PROOFS PACKAGE REPORT
# KAMOTSU is the prover, PROOFS the program of libraries/studies/proofs.sh,
# PACKAGE the exported num_bigint and REPORT its coverage report.
#
# A 0.2 manifest alone keeps the 0.1 slice bound for programs with no 0.2
# constructs. The harness observes the clock to select the full length domain.
# This only generates proofs. No clock read is executed.
set -eu
export LC_ALL=C
[ "$#" = 4 ] || { echo "usage: check.sh KAMOTSU PROOFS PACKAGE REPORT" >&2; exit 2; }
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
tool=$(absolute "$1")
proofs=$(absolute "$2")
package=$(CDPATH='' cd "$3" && pwd -P)
report=$(absolute "$4")
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$here/../../studies/prover.sh"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-bigint.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

[ "${package##*/}" = num_bigint ] || { echo "check.sh: expected an exported num_bigint" >&2; exit 2; }
copy_packages "${package%/*}" "$tmp/work"
library=$tmp/work/num_bigint
harness=$tmp/work/harness
mkdir -p "$harness/src"
cp "$here/Kamotsu.toml.in" "$harness/Kamotsu.toml"
cp "$here/main.mkt" "$harness/src/main.mkt"
isolated "$tool" --package "$harness" proof-coverage --report "$tmp/wide.json"
goals=$(sed -n 's/^.*"total": *\([0-9][0-9]*\).*$/\1/p' "$report")
"$proofs" coverage "$tmp/wide.json" harness "$goals" makoto-linear/4 "$report"

# Both edits pass on 0.1 slices. The wider program admits a full word of bytes
# and must reject each edit for the expected reason.
source=$library/src/signed_le.mkt
cp "$source" "$tmp/original"
check_edit() {
    "$proofs" edit "$tmp/original" "$1" "$3" "$4" > "$tmp/changed"
    cp "$tmp/changed" "$source"
    prove "$library" "signed_le::$1" "$tmp/narrow"
    "$proofs" outcome --rows "$tmp/narrow" "signed_le::$1" "$status" "$tmp/narrow" - -
    prove "$harness" "signed_le::$1" "$tmp/wide"
    "$proofs" outcome --rows "$tmp/narrow" "signed_le::$1" "$status" "$tmp/wide" - "$2"
    cp "$tmp/original" "$source"
}
line='let n = biguint::significant_len(&magnitude);'
check_edit encoded_len s0.assert.1 "$line" "assert magnitude.len() < usize::MAX;\\n    $line"
check_edit write s42.postcondition.1 'if n == 0 || start >' 'if start >'
echo "num_bigint replayed $goals linked 0.2 obligations. Both unsafe edits reopened the expected goals on wide slices."
