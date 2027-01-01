#!/bin/sh
# Check the modules of ordinary numeric fitting against recordings.
#   check.sh [COMPILER]        (default target/toolchain/makoto-seed)
# Set PROGRAM and TESTS to programs that build.sh made before. CASES names
# the runs that are wanted, all of them without it.
#
# recorded.tar.gz comes from the command built from revision 48cecfbf:
#   cases.txt    a name, a package and the words after `kamotsu learn` for
#                each run. @ is the directory of the input files
#   NAME/        its learn.json and the module of the target. Without them
#                `refusal`, or `unproved`: how many attempts had no proof
#   bad.txt      what it says about each file of bad/
#   cores/       the packages, and what it published for each run, in Core
# Everything is compared up to the proof: the order of the attempts, the
# members `model` and `validation`, and each byte of the module. That revision
# had no error trees, no sums of trees and no fold columns, so the program runs
# its search here (`earlier`). command-check.sh has the search of the command.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
here=$root/toolchain/learn/numeric_command
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
compiler=$(absolute "${1:-$root/target/toolchain/makoto-seed}")
tmp=$(mktemp -d "${TMPDIR:-/tmp}/lnum-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export TMPDIR="$tmp"
program=$(absolute "${PROGRAM:-$tmp/learn-fit}")
tests=$(absolute "${TESTS:-$tmp/lnum_tests}")
if [ ! -x "$program" ] || [ ! -x "$tests" ]; then sh "$here/build.sh" "$compiler" "$program" "$tests"; fi
gzip -dc "$here/recorded.tar.gz" | (cd "$tmp" && tar -xf -)
saved=$tmp/recorded
wanted=" ${CASES:-} "
failed=0
fail() { echo "check.sh: $*" >&2; failed=1; }

"$tests" || fail "a unit test failed"

# options NAME WORD ...: the file of words that the program reads.
options() {
    : > "$tmp/options"
    for word in "$@"; do
        case $word in @*) word=$saved/inputs/${word#@} ;; esac
        printf '%s\0' "$word" >> "$tmp/options"
    done
}

bad=0
while IFS= read -r line; do
    number=${line%% *}
    options --item contrast::distance --as contrast::preview --max-error 0 --inputs "$saved/bad/$number.json"
    code=0
    "$program" "$saved/cores/contrast" "$tmp/options" > "$tmp/out" 2> "$tmp/err" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ] || [ "$(cat "$tmp/err")" != "${line#* }" ]; then
        fail "file $number: exit status $code, $(cat "$tmp/err")"
    fi
    bad=$((bad+1))
done < "$saved/bad.txt"

runs=0
refused=0
while read -r name package words; do
    case $wanted in "  "|*" $name "*) ;; *) continue ;; esac
    # No word has a blank.
    # shellcheck disable=SC2086
    options $words
    code=0
    if [ -f "$saved/$name/refusal" ]; then
        "$program" earlier "$saved/cores/$package" "$tmp/options" > "$tmp/out" 2> "$tmp/err" || code=$?
        sed "s|@/|$saved/inputs/|" "$saved/$name/refusal" > "$tmp/want"
        if [ "$code" != 1 ] || [ -s "$tmp/out" ] || ! cmp -s "$tmp/err" "$tmp/want"; then fail "$name: exit status $code, $(cat "$tmp/err")"; fi
        refused=$((refused+1))
        continue
    fi
    runs=$((runs+1))
    if [ -f "$saved/$name/unproved" ]; then
        # No attempt has a proof, so the recorded run ends without a report.
        "$program" earlier "$saved/cores/$package" "$tmp/options" > "$tmp/out" 2> "$tmp/err" || fail "$name: $(cat "$tmp/err")"
        n=$(grep -c '^attempt: ' "$tmp/out") || :
        [ "$n" = "$(cat "$saved/$name/unproved")" ] || fail "$name: $n attempts"
        continue
    fi
    "$program" report "$saved/$name/learn.json" > "$tmp/want"
    attempt=$(sed -n 's/^selected: //p' "$tmp/want")
    file=$(cd "$saved/$name" && echo *.mkt)
    "$program" earlier "$saved/cores/$package" "$tmp/options" "$attempt" "$saved/packages/$package/src/$file" "$saved/cores/$name.new" \
        > "$tmp/out" 2> "$tmp/err" || { fail "$name: $(cat "$tmp/err")"; continue; }
    # The report ends with the attempt that was accepted.
    awk -v last="$attempt" '/^selected: /{ on = 1 } on || (/^attempt: / && n++ <= last) { print } /^validation: /{ exit }' "$tmp/out" > "$tmp/got"
    cmp -s "$tmp/want" "$tmp/got" || { fail "$name: the report differs"; diff "$tmp/want" "$tmp/got" | cut -c1-600 >&2 || :; }
    awk 'on { print } /^validation: /{ on = 1 }' "$tmp/out" > "$tmp/$file"
    cmp "$saved/$name/$file" "$tmp/$file" || fail "$name: the module differs"
done < "$saved/cases.txt"

[ "$failed" = 0 ] || exit 1
echo "$bad input files, $runs runs and $refused refusals passed"
