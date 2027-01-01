#!/bin/sh
# What the tests of Rust expect of the Lean text, as far as they are about it.
#   tests.sh PROGRAM [EXPECTATIONS]       (default cases/tests.txt)
#
# crates/makoto-core/src/equivalence/lean/{tests,values}.rs build small Core
# programs without a source. cases/tests-*.json are the same programs, and
# cases/tests.txt has the strings that Rust's tests name. Its fields are
#   TEST PROGRAM FORM LEFT RIGHT KIND STRING, with a tab between two.
#   has, not    the text has the string, or does not. \n is a new line.
#   order A|B   the first A stands before the first B
#   loops N     the number of steps of the plan
#   proof JSON  the steps, with the names of each object in order
#   refused W   no text, and Rust's message has the word W
#   none        no text
# These programs pass no proof of safety. So they reach lines of the
# generator that no accepted pair of functions reaches.
# It prints every expectation that is not met and fails if there is one.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
program=$1
list=${2:-$here/cases/tests.txt}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/lean-tests.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
wrong=0
tab=$(printf '\t')
while IFS="$tab" read -r test core form left right kind string; do
    made=1
    "$program" "$form" "$here/cases/tests-$core.json" "test::$left" "test::$right" > "$tmp/text" 2> "$tmp/words" < /dev/null || made=0
    # One line, with \n for its ends, so that a string can go over a line.
    awk '{ printf "%s\\n", $0 }' "$tmp/text" > "$tmp/line"
    good=0
    case $kind in
        has) if [ $made = 1 ] && grep -qF -e "$string" "$tmp/line"; then good=1; fi ;;
        not) if [ $made = 1 ] && ! grep -qF -e "$string" "$tmp/line"; then good=1; fi ;;
        order) if [ $made = 1 ] && STRING=$string awk '{ n = split(ENVIRON["STRING"], s, "|"); a = index($0, s[1]); b = index($0, s[2]); exit !(n == 2 && a > 0 && b > a) }' "$tmp/line"; then good=1; fi ;;
        loops) if [ $made = 1 ] && [ "$(cut -d' ' -f1 "$tmp/text")" = "$string" ]; then good=1; fi ;;
        proof) if [ $made = 1 ] && grep -qF -e "\"proof\":$string," "$tmp/line"; then good=1; fi ;;
        refused) if [ $made = 0 ] && [ ! -s "$tmp/text" ] && grep -qF "unsupported loop alignment" "$tmp/words" && grep -qF -e "$string" "$tmp/words"; then good=1; fi ;;
        none) if [ $made = 0 ] && [ ! -s "$tmp/text" ] && [ -s "$tmp/words" ]; then good=1; fi ;;
    esac
    # Rust asks the same of every plain text.
    if [ "$form" = text ] && [ $made = 1 ]; then
        [ "$(tail -n 1 "$tmp/text")" = "#print axioms MakotoProof.equivalent" ] || good=0
        grep -qF "∃ o, L h args = some o ∧ R h args = some o" "$tmp/line" || good=0
    fi
    [ $good = 1 ] || { echo "$test: $form $left $right $kind $string ($(head -c 200 "$tmp/words"))"; wrong=$((wrong + 1)); }
done < "$list"
[ "$wrong" -eq 0 ]
