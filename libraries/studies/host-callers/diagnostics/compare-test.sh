#!/bin/sh
# Test that compare.sh refuses wrong programs, cases and answers.
#   compare-test.sh
# The programs here are shell scripts, so nothing is compiled.
set -eu
export LC_ALL=C
[ "$#" = 0 ] || { echo "usage: compare-test.sh" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-compare-test.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir -p "$tmp/bin" "$tmp/programs" "$tmp/export/iroha" "$tmp/other/toml"
count=0
# script FILE COMMANDS
script() { printf '#!/bin/sh\n%s\n' "$2" > "$tmp/$1"; chmod +x "$tmp/$1"; }
# want STATUS TEXT NAME PROGRAM EXPORT
want() {
    status=0
    BIN=$tmp/bin PROGRAMS=$tmp/programs sh "$here/compare.sh" "$4" "$tmp/$5" > "$tmp/out" 2> "$tmp/err" || status=$?
    if [ "$status" != "$1" ] || { [ -n "$2" ] && ! grep -qF -- "$2" "$tmp/err"; }; then
        cat "$tmp/err" >&2
        echo "compare-test.sh: $3: status $status" >&2
        exit 1
    fi
    count=$((count + 1))
}
lines() { awk -F '\t' -v name="$1" '$1 == name && ($2 == "output" || $2 == "tests") { print $3 }' "$here/comparisons.tsv"; }
good='echo "Makoto runtime check failed" >&2; exit 101'

script bin/makoto-package 'echo lock'
script programs/contract_control "$good"
lines membership > "$tmp/programs/answers"
[ -s "$tmp/programs/answers" ] || { echo "compare-test.sh: no expected answers" >&2; exit 1; }
script programs/membership "cat '$tmp/programs/answers'"
want 0 '' 'the expected answers' membership export
grep -q '^Source lock [0-9a-f]\{64\}$' "$tmp/out" || { echo "compare-test.sh: no source lock" >&2; exit 1; }
want 2 'Unknown comparison absent.' 'an unknown name' absent export
want 2 'membership needs an export of: iroha iroha_p2p.' 'another export' membership other

for control in 'exit 0' 'exit 101' 'echo "Makoto runtime check failed"' 'echo another error >&2; exit 101'; do
    script programs/contract_control "$control"
    want 1 'The contracts are not enforced.' "the control: $control" membership export
done
script programs/contract_control "$good"

script programs/membership "sed 's/169/168/' '$tmp/programs/answers'"
want 1 'Unexpected comparison counts for membership.' 'a missing call' membership export
script programs/membership 'exit 0'
want 1 'Unexpected comparison counts for membership.' 'no answers' membership export
script programs/membership "cat '$tmp/programs/answers'; echo more"
want 1 'Unexpected comparison counts for membership.' 'another line' membership export
script programs/membership "cat '$tmp/programs/answers'; exit 1"
want 1 '' 'a program that fails at the end' membership export

# signature reads the cases of a second program, whose digest is pinned.
script programs/signature_cases 'echo 00'
lines signature > "$tmp/programs/answers"
script programs/signature "cat '$tmp/programs/answers'"
want 1 'The cases of signature have changed.' 'changed cases' signature export

# examples counts its tests in a second file.
script programs/examples 'exit 0'
lines examples > "$tmp/programs/examples.tests"
want 0 '' 'the expected tests' examples export
echo '1 tests and 1 examples held, 0 examples omitted' > "$tmp/programs/examples.tests"
want 1 'Unexpected comparison counts for examples.' 'other tests' examples export
lines examples > "$tmp/programs/examples.tests"
script programs/examples 'exit 101'
want 101 '' 'a test that fails' examples export
echo "compare.sh passed $count cases"
