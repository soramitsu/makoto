#!/bin/sh
# Selected statements and original declarations from the independent
# httparse archive 82ddec12373e2898f8c51bf87a9ecb2409ec16929a5bb8b398c31e8094355fe6.
set -eu
derive=$1
coverage=archive-coverage-v261
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-linecut.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

check() {
    expected=$1
    shift
    code=0
    "$derive" "$@" > "$work/out" 2> "$work/err" || code=$?
    if [ "$code" != "$expected" ]; then
        echo "Expected $expected, got $code for $*" >&2
        cat "$work/err" >&2
        exit 1
    fi
    if [ "$expected" = 1 ]; then test ! -s "$work/out"; fi
}

digest() {
    if command -v sha256sum >/dev/null 2>&1; then hash=$(sha256sum < "$1")
    else hash=$(shasum -a 256 < "$1")
    fi
    echo "$hash" | cut -d' ' -f1
}

positive() {
    check 0 "$coverage" "$1" "$(digest "$1")"
    grep -q "^total $total .* open 0$" "$work/out"
    grep -q " $labels " "$work/out"
}

pack() {
    printf '%s\000%s\000' "$(cat "$work/key$1")" "$(cat "$2")"
}

fixture() {
    total=$2
    pin=$3
    labels=$4
    gzip -dc "$here/maintainer/linecut/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v257 archive-coverage-v259; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 5 .* open 5$' "$work/out"
    done
    positive "$work/claims"
    tr '\000' '\037' < "$work/claims" | sed "$5" | tr '\037' '\000' > "$work/renamed"
    if cmp -s "$work/claims" "$work/renamed"; then exit 1; fi
    positive "$work/renamed"

    # The selected records contain no unit separator. Reconstruct
    # the exact original bytes before changing any individual field.
    tr '\000' '\037' < "$work/claims" | awk -v dir="$work" '
        BEGIN { RS = "\037" }
        NR == 1 { printf "%s", $0 > (dir "/defs"); next }
        NR % 2 == 0 { key = $0; next }
        {
            n = int(NR / 2)
            printf "%s", $0 > (dir "/" n)
            printf "%s", key > (dir "/key" n)
        }
    '
    cat "$work/defs" > "$work/packed"
    printf '\000' >> "$work/packed"
    cp "$work/packed" "$work/changed"
    i=1
    while [ "$i" -le "$total" ]; do
        pack "$i" "$work/$i" >> "$work/packed"
        i=$((i+1))
    done
    cmp "$work/packed" "$work/claims"
}

mutate() {
    sed "$2" "$work/$1" > "$work/edit"
    if [ "$(cat "$work/edit")" = "$(cat "$work/$1")" ]; then exit 1; fi
    pack "$1" "$work/edit" >> "$work/changed"
}

reject_changes() {
    count=$1
    check 3 "$coverage" "$work/changed" "$(digest "$work/changed")"
    grep -q "^total $count .* open $count$" "$work/out"
    check 1 "$coverage" "$work/changed" "$pin"
}

start_batch() {
    sed "$1" "$work/defs" > "$work/changed"
    if [ -n "$1" ] && cmp -s "$work/defs" "$work/changed"; then exit 1; fi
    printf '\000' >> "$work/changed"
}

changed_equation() {
    start_batch "$1"
    shift
    for item do pack "$item" "$work/$item" >> "$work/changed"; done
    reject_changes "$#"
}

fixture claims 5 43e25b59fd1c156e39ef6aff28c3530eecf07dc4867608e9069e0b1c4320f282 \
    'boundary_cut 1 boundary_last 1 boundary_miss 2 boundary_example 1' \
    's/httparse/scanner/g;s/sf_header_tail/sf_search/g;s/sf_separator/sf_marker/g;s/sf_clear_prefix/sf_clear/g;s/x0_/x0_arg_/g;s/b0_end/b0_limit/g;s/b2_i/b2_cursor/g;s/cr3/cr90/g'

# Vary the list length and move the first complete marker. For the closed
# example, the second byte now starts a partial attempt before the hit.
start_batch ''
for i in 1 2 3 4; do
    mutate "$i" '2s/(\[/([(99 : Int), /;3s/(38 : Int)/(39 : Int)/g'
done
mutate 5 's/(6 : Int)/(7 : Int)/g;s/(120 : Int),/(98 : Int), (13 : Int),/g;s/(some (5 : Int))/(some (6 : Int))/g'
positive "$work/changed"

# Exhaustion and a second complete marker both exercise first-hit semantics.
start_batch ''
for i in 1 2 3 4; do pack "$i" "$work/$i" >> "$work/changed"; done
mutate 5 's/(10 : Int), (121 : Int)/(11 : Int), (121 : Int)/g;s/(some (5 : Int))/(none : Option Int)/g'
positive "$work/changed"
double='s/(6 : Int)/(9 : Int)/g;s/(121 : Int)/(13 : Int), (10 : Int), (13 : Int), (10 : Int)/g'
start_batch ''
for i in 1 2 3 4; do pack "$i" "$work/$i" >> "$work/changed"; done
mutate 5 "$double"
positive "$work/changed"

# Reverse every conclusion or select the wrong endpoint.
start_batch ''
mutate 1 '$s/(none : Option Int)/(some (37 : Int))/'
mutate 2 '$s/ = / ≠ /'
mutate 3 '$s/(none : Option Int)/(some (38 : Int))/'
mutate 4 '$s/(none : Option Int)/(some (38 : Int))/'
mutate 5 "$double;s/(some (5 : Int))/(some (9 : Int))/g"
reject_changes 5

# Change the requested range or invalidate an implication.
start_batch ''
mutate 1 '/h5 :/s/(1 : Int)/(0 : Int)/'
mutate 2 '/h18 :/s/(4 : Int)/(3 : Int)/'
mutate 3 '/h37 :/s/(3 : Int)/(4 : Int)/'
mutate 4 '/h52 :/s/ + / - /'
mutate 5 's/(6 : Int)/(7 : Int)/g'
reject_changes 5
start_batch ''
mutate 1 '/h7 :/s/(0 : Int)/(-1 : Int)/'
mutate 2 '/h32 :/s/(some t7_0)/(none : Option Int)/'
mutate 3 '/h45 :/s/t9_0 + (4 : Int)/t9_0 + (3 : Int)/'
mutate 4 '/h58 :/s/t13_0 ≤ (Makoto.Seq.len x0_h)/t13_0 ≤ (t13_0 + (1 : Int))/'
mutate 5 's/ = (13 : Int)/ = (10 : Int)/'
reject_changes 5

# Earlier marker, missing final LF, changed receiver or aliases and first
# occurrence of the literal. All bytes must agree with the checked range.
start_batch ''
mutate 1 '2s/(72 : Int), (84 : Int), (84 : Int), (80 : Int)/(13 : Int), (10 : Int), (13 : Int), (10 : Int)/'
mutate 2 '2s/(10 : Int)]/(11 : Int)]/'
mutate 3 '/h46 :/s/= cr17/= cr9/'
mutate 4 '/h60 :/s/= t14_0/= t6_0/'
mutate 5 's/(120 : Int)/(99 : Int)/'
reject_changes 5
start_batch ''
mutate 1 '2s/(72 : Int)/(256 : Int)/'
mutate 2 '2s/(72 : Int)/(256 : Int)/'
mutate 5 's/(120 : Int)/(256 : Int)/g'
reject_changes 3

# Check recursive control flow and both dependencies independently.
changed_equation '60s/(13 : Int)/(12 : Int)/' 1 2 5
changed_equation '66s/x0_left < (4/x0_left < (5/' 1 2 5
changed_equation '66s/x0_at + (1/x0_at + (2/' 1 2 5
changed_equation '66s/sf_separator/sf_other/' 1 2 5
changed_equation '67s/+ (1/+ (2/' 1 2 5
changed_equation '59,61H;$G' 1 2 5
changed_equation '63s/ < x0_stop/ ≤ x0_stop/' 5
changed_equation '63s/sf_separator/sf_other/' 5
echo 'Verified 5 boundary claims with renamed symbols, new lengths, missing and repeated markers. Refused 43 changes.'
