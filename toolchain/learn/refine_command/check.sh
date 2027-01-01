#!/bin/sh
# Check the candidates of `kamotsu learn --synthesize` and `--superoptimize`.
#   [MAKOTOC=PATH] check.sh TOOLS [GROUP ...]
# TOOLS is a directory that build.sh made.
#   units      the tests of the modules
#   harness    lref_harness.mkt has the texts of harness_*
#   schedules  the rearranged bodies of each program in schedules.txt: their
#              number, order, families and texts
#   families   the same for the families of one rule, as --schedule-families
#              keeps them
#   guards     guard order, success-only work and arm counts before and
#              after changing the program
#   search     the bodies that a search with a budget tries, and the attempt
#              from which each one starts
#   tampered   another program, verdict or budget is noticed
#   neighbors  the neighbours of three bodies have the families of neighbors.txt
#              and are equal to the body or not: both tests of neighbors.rs
#   verdicts   every rearranged body of these programs is equal to the original
#              or not, as recorded: the assertions of schedules/*.rs. MAKOTOC,
#              the one of toolchain/front as in ../compare_command/check.sh,
#              prints the Core programs. It judges some 44000 bodies.
# The last two groups need MAKOTOC. Without it they are only run if they are
# named, and then fail.
set -eu
if [ "$#" -lt 1 ]; then echo "usage: check.sh TOOLS [GROUP ...]" >&2; exit 2; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
case $1 in /*) tools=$1 ;; *) tools=$PWD/$1 ;; esac
shift
if [ "$#" = 0 ]; then
    set -- units harness schedules families guards search tampered
    if [ -n "${MAKOTOC:-}" ]; then set -- "$@" neighbors verdicts; else echo "check.sh: neighbors and verdicts are not checked without MAKOTOC"; fi
fi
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
    "$tools/cases" guards "$tmp/guards.mkt" exact exact || fail "guard order"
    good
    "$tools/cases" stride "$tmp/stride.mkt" exact exact || fail "success-only work"
    good
    [ "$(count '' 'arm-guard-join|arm-guard-split')" = 33 ] || fail "not 33 guarded arms"
    good
    change='s/return value;/return Event::Hit(value, s.a ^ s.b, s.c);/'
    [ "$(count "$change" payload-arm)" = 18 ] || fail "not 18 arms for a result with three values"
    [ "$(grep -Ec '^[a-z-]+ [0-9]+$' "$tmp/out")" -lt 3488 ] || fail "these arms do not fit in the limit of 3488 bodies"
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

# The bodies of `cases schedules` in files of 60 functions, for one program.
# FILTER is empty or has the families to keep, MOST is empty or their number.
# Each body has its length.
cat > "$tmp/split.awk" <<'X'
BEGIN { count = split(filter,part,","); for (i = 1; i <= count; i++) keep[part[i]] = 1 }
FNR == NR { text = text $0 "\n"; if ($0 ~ /fn preview\(/) { head = $0; sub(/.*fn preview/,"",head); sub(/\{.*/,"",head) } next }
!inside { family = $1; size = $2+0; body = ""; inside = 1; next }
{
    body = body (body == "" ? "" : "\n") $0
    if (length(body) < size) next
    if (length(body) > size) { print "a body has another length" > "/dev/stderr"; exit 1 }
    inside = 0
    if (filter != "" && !(family in keep)) next
    if (most != "" && n == most+0) next
    if (n%60 == 0) { if (out != "") { print "fn main() {}" > out; close(out) } out = dir "/part" int(n/60) ".mkt"; printf "%s", text > out; names = dir "/part" int(n/60) ".names"; printf "" > names }
    print "fn preview_" n head body > out
    print "main::preview_" n > names
    n++
}
END { if (inside) exit 1; if (out != "") { print "fn main() {}" > out } print n+0 }
X

package() {
    [ -n "${MAKOTOC:-}" ] || fail "this group needs MAKOTOC"
    mkdir -p "$tmp/std" "$tmp/package/src"
    cp "$here/../../../std/intrinsics.spec.mkt" "$tmp/std/"
    cat > "$tmp/package/Kamotsu.toml" <<'X'
[package]
name = "judged"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
X
}

# judge NAME [FILTER [MOST]]: a line + or - in $tmp/signs for each body of $tmp/out,
# with the other functions of $tmp/judged.text. Sets n to their number.
judge() {
    rm -rf "$tmp/parts"; mkdir "$tmp/parts"
    n=$(LC_ALL=C awk -v dir="$tmp/parts" -v filter="${2:-}" -v most="${3:-}" -f "$tmp/split.awk" "$tmp/judged.text" "$tmp/out")
    : > "$tmp/signs"
    part=0
    while [ -f "$tmp/parts/part$part.mkt" ]; do
        cp "$tmp/parts/part$part.mkt" "$tmp/package/src/main.mkt"
        "$MAKOTOC" emit-core --std "$tmp/std" "$tmp/package" > "$tmp/core" 2> "$tmp/err" || { cat "$tmp/err" >&2; fail "$1: the front end refuses a candidate"; }
        # The names have no spaces.
        # shellcheck disable=SC2046
        "$tools/judge" "$tmp/core" main::exact $(cat "$tmp/parts/part$part.names") >> "$tmp/signs" || fail "$1: no verdict"
        part=$((part+1))
    done
}

neighbors() {
    package
    awk -v dir="$tmp" '/^== / { name = $2; next } name == "" || /^$/ { next } /^-- / { sub(/^-- /,""); print name, $0 > (dir "/near"); next } { print > (dir "/near_" name ".mkt") }' "$here/neighbors.txt"
    while read -r name limit first families signs; do
        cp "$tmp/near_$name.mkt" "$tmp/judged.text"
        "$tools/cases" neighbors "$tmp/judged.text" exact "$limit" > "$tmp/out"
        got=$(grep -E '^[a-z-]+ [0-9]+$' "$tmp/out" | sed -n "1,${first}s/ .*//p" | paste -s -d , -)
        [ "$got" = "$families" ] || fail "$name has the neighbours $got instead of $families"
        judge "$name" "" "$first"
        got=$(tr -d '\n' < "$tmp/signs")
        [ "$got" = "$signs" ] || fail "$name has the verdicts $got instead of $signs"
        good
    done < "$tmp/near"
}

# verdict NAME RUNS COUNT [FILTER]
verdict() {
    { awk -v name="$1" '/^== / { on = 0; for (i = 2; i <= NF; i++) if ($i == name) on = 1; next } on' "$here/types.txt"; cat "$tmp/$1.mkt"; } > "$tmp/judged.text"
    "$tools/cases" schedules "$tmp/$1.mkt" exact preview > "$tmp/out"
    judge "$1" "${4:-}"
    [ "$n" = "$3" ] || fail "$1 has $n candidates, not $3"
    got=$(awk 'BEGIN { last = "+" } $0 != last { printf "%s%d", comma, run; comma = ","; run = 0; last = $0 } { run++ } END { printf "%s%d\n", comma, run }' "$tmp/signs")
    [ "$got" = "$2" ] || fail "$1 has the verdicts $got instead of $2"
}

verdicts() {
    package
    judged=0
    while read -r name kind runs more; do
        case $kind in
        schedules) verdict "$name" "$runs" "${more%% *}" ;;
        families) rest=${more#* }; verdict "$name" "$runs" "${rest%% *}" "${more%% *}" ;;
        *) continue ;;
        esac
        judged=$((judged+n))
        good
    done < "$tmp/list"
    echo "$judged candidates judged"
    if (verdict motion 2,1,1 4) > "$tmp/log" 2>&1; then fail "another verdict is not noticed"; fi
    good
}

for group do
    case $group in units|harness|schedules|families|guards|search|tampered|neighbors|verdicts) "$group" ;; *) fail "unknown group $group" ;; esac
done
echo "$passed checks passed"
