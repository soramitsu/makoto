#!/bin/sh
# Check the models of wide records against recordings.
#   check.sh [COMPILER [TOOLS]]     (default target/toolchain/makoto-seed)
# Set PROGRAM to a program that build.sh made before. TOOLS is the directory
# with `makotoc` and `kamotsu` of a Makoto installation. With it the learned
# bodies are also compiled and tested in their packages. Without it that part
# is not run, and the last line says so.
#
# recorded.tar.gz comes from the command built from revision 48cecfbf, run on
# the packages in packages/. cores/ has their canonical Core. reports/ has the
# members `model` and `validation` and the published body of each run in
# runs.txt, candidates/ the Core of the published packages, and refusals.txt
# the words of each refusal. others.txt has the requests without a method that
# the command gave to another learner. That revision writes fewer members than the
# checkout. newer.txt names every member that it does not have, and nothing
# else may differ.
# asserted/ has what crates/kamotsu/tests/learn/bit_tree.rs and
# crates/kamotsu/src/commands/learn/bit_tree/cases.rs require of the runs that
# the revision does not know: the values, and in limits.txt the bounds.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
here=$root/toolchain/learn/wide_command
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
compiler=$(absolute "${1:-$root/target/toolchain/makoto-seed}")
tools=${2:+$(absolute "$2")}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/lwide-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export TMPDIR="$tmp" LC_ALL=C
program=$(absolute "${PROGRAM:-$tmp/learn-wide}")
[ -x "$program" ] || sh "$here/build.sh" "$compiler" "$program"
gzip -dc "$here/recorded.tar.gz" | (cd "$tmp" && tar -xf -)
saved=$tmp/recorded
tab=$(printf '\t')
failed=0
fail() { echo "check.sh: $*" >&2; failed=1; }

# A run of the program: status in $code, its outputs in out and err.
# shellcheck disable=SC2086
run() { code=0; "$program" "$@" > "$tmp/out" 2> "$tmp/err" || code=$?; }
refused() { # NAME TEXT
    [ "$code" = 1 ] && [ ! -s "$tmp/out" ] && [ "$(cat "$tmp/err")" = "$2" ] || fail "$1: status $code, $(cat "$tmp/err"), not the refusal $2"
}
# The report is the last line of `fit`, and the body is everything before it.
split() { sed '$d' "$tmp/out" > "$tmp/body"; tail -n 1 "$tmp/out" > "$tmp/model"; }
# Members that only one report has, or that are not equal, but for those
# whose names the expression $3 has.
same() { # NAME REPORT RECORDED [NAMES]
    "$program" differ "$2" "$3" > "$tmp/differ" || { fail "$1: cannot compare the reports"; return; }
    if [ "${4:-}" ]; then grep -v -E "$4" "$tmp/differ" > "$tmp/rest" || :; else cp "$tmp/differ" "$tmp/rest"; fi
    [ ! -s "$tmp/rest" ] || fail "$1: $(head -n 5 "$tmp/rest")"
}
newer=$(paste -s -d '|' "$saved/newer.txt")

# Columns and refusals of the layout.
count=0
while IFS="$tab" read -r name core arguments text; do
    # The arguments have no blanks inside.
    # shellcheck disable=SC2086
    run fit "$saved/cores/$core.core" $arguments
    refused "$name" "$text"
    count=$((count+1))
done < "$saved/refusals.txt"
echo "$count refusals have the recorded words"

# Requests without a method that do not belong here.
count=0
while IFS="$tab" read -r name core arguments; do
    # shellcheck disable=SC2086
    run fit "$saved/cores/$core.core" $arguments
    refused "$name" "not a wide record"
    count=$((count+1))
done < "$saved/others.txt"
echo "$count requests are left to the other learners"

# Every row, answer, step, model and body.
count=0
while IFS="$tab" read -r name core arguments; do
    # shellcheck disable=SC2086
    run fit "$saved/cores/$core.core" $arguments
    if [ "$code" != 0 ]; then fail "$name: status $code, $(cat "$tmp/err")"; continue; fi
    split
    cmp -s "$tmp/body" "$saved/reports/$name.body" || fail "$name: another body"
    same "$name" "$tmp/model" "$saved/reports/$name.model" "$newer"
    # shellcheck disable=SC2086
    run validate "$saved/cores/$core.core" "$saved/candidates/$name.core" $arguments
    if [ "$code" != 0 ]; then fail "$name: validation has status $code, $(cat "$tmp/err")"; continue; fi
    same "$name" "$tmp/out" "$saved/reports/$name.validation"
    count=$((count+1))
done < "$saved/runs.txt"
echo "$count models have the recorded body, report and validation"
[ "$failed" = 0 ] || exit 1
