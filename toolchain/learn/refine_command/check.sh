#!/bin/sh
# Check the candidates of `kamotsu learn --synthesize` and `--superoptimize`.
#   check.sh TOOLS [GROUP ...]
# TOOLS is a directory that build.sh made.
#   units      the tests of the modules
#   harness    lref_harness.mkt has the texts of harness_*
#   schedules  the rearranged bodies of each program in schedules.txt: their
#              number, order, families and texts
#   families   the same for the families of one rule, as --schedule-families
#              keeps them
#   guards     the number of the guarded arms of one program and of two
#              changed ones, as the unit tests of revision 48cecfbf have it
#   search     the bodies that a search with a budget tries, and the attempt
#              from which each one starts
#   tampered   another program, verdict or budget is noticed
set -eu
if [ "$#" -lt 1 ]; then echo "usage: check.sh TOOLS [GROUP ...]" >&2; exit 2; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
case $1 in /*) tools=$1 ;; *) tools=$PWD/$1 ;; esac
shift
[ "$#" -gt 0 ] || set -- units harness schedules families guards search tampered
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-refine.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "check.sh: $*" >&2; exit 1; }
passed=0
good() { passed=$((passed+1)); }

# One file for each program, and the recorded lines with its name before them.
awk -v dir="$tmp" '
    /^== / { name = $2; next }
    name == "" { next }
    /^-- / { sub(/^-- /, ""); print name, $0 > (dir "/list"); next }
    { print > (dir "/" name ".mkt") }' "$here/schedules.txt"

units() { "$tools/tests" > "$tmp/log" 2>&1 || { cat "$tmp/log" >&2; fail "a unit test failed"; }; good; }

harness() { sh "$here/harness.sh" | cmp - "$here/lref_harness.mkt" || fail "lref_harness.mkt is not the output of harness.sh"; good; }

schedules() {
    while read -r name kind runs want; do
        [ "$kind" = schedules ] || continue
        got=$("$tools/cases" digest "$tmp/$name.mkt" exact preview "$runs")
        [ "$got" = "$want" ] || fail "$name has the candidates $got instead of $want"
        good
    done < "$tmp/list"
}

families() {
    while read -r name kind runs filter want; do
        [ "$kind" = families ] || continue
        got=$("$tools/cases" digest "$tmp/$name.mkt" exact preview "$runs" "$filter")
        [ "$got" = "$want" ] || fail "$name has the candidates $got instead of $want in $filter"
        good
    done < "$tmp/list"
}

# count TEXT PATTERN: the candidates of the program `guards` with this change
count() {
    sed "$1" "$tmp/guards.mkt" > "$tmp/other.mkt"
    "$tools/cases" schedules "$tmp/other.mkt" exact preview > "$tmp/out"
    grep -Ec "^($2) [0-9]+\$" "$tmp/out" || true
}

guards() {
    [ "$(count '' 'arm-guard-join|arm-guard-split')" = 33 ] || fail "not 33 guarded arms"
    good
    change='s/return value;/return Event::Hit(value, s.a ^ s.b, s.c);/'
    [ "$(count "$change" payload-arm)" = 18 ] || fail "not 18 arms for a result with three values"
    good
    change='s/match s\.key/match fetch(\&mut s)/'
    [ "$(count "$change" 'arm-guard-join|arm-guard-split')" = 0 ] || fail "a guard crosses a call that changes the state"
    grep -q 'fetch(&mut s)' "$tmp/other.mkt" || fail "the program did not change"
    good
}

search() {
    while read -r name kind runs budget want; do
        [ "$kind" = search ] || continue
        got=$("$tools/cases" digest "$tmp/$name.mkt" exact preview "$runs" "$budget")
        [ "$got" = "$want" ] || fail "$name tries $got instead of $want with the budget $budget"
        good
    done < "$tmp/list"
}

tampered() {
    want=$(sed -n 's/^motion schedules 1,1,1,1 //p' "$tmp/list")
    [ -n "$want" ] || fail "the case motion has no recorded candidates"
    sed 's/s\.x = 7;/s.x = 8;/' "$tmp/motion.mkt" > "$tmp/other.mkt"
    cmp -s "$tmp/motion.mkt" "$tmp/other.mkt" && fail "the program did not change"
    [ "$("$tools/cases" digest "$tmp/other.mkt" exact preview 1,1,1,1)" != "$want" ] || fail "another program has the same candidates"
    [ "$("$tools/cases" digest "$tmp/motion.mkt" exact preview 1,1,2)" != "$want" ] || fail "another verdict has the same candidates"
    want=$(sed -n 's/^inverted search \([^ ]*\) 16 /\1 /p' "$tmp/list")
    [ -n "$want" ] || fail "the case inverted has no recorded search"
    [ "$("$tools/cases" digest "$tmp/inverted.mkt" exact preview "${want%% *}" 15)" != "${want#* }" ] || fail "another budget has the same attempts"
    good
    code=0
    printf 'fn exact( {\n' > "$tmp/broken.mkt"
    "$tools/cases" schedules "$tmp/broken.mkt" exact preview > "$tmp/out" 2> "$tmp/err" || code=$?
    [ "$code" = 1 ] && [ ! -s "$tmp/out" ] && [ "$(cat "$tmp/err")" = "the source does not parse" ] || fail "a broken program has candidates"
    good
}

for group do
    case $group in units|harness|schedules|families|guards|search|tampered) "$group" ;; *) fail "unknown group $group" ;; esac
done
echo "$passed checks passed"
