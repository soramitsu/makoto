#!/bin/sh
# Selected statements and original declarations from the independent
# httparse archive 82ddec12373e2898f8c51bf87a9ecb2409ec16929a5bb8b398c31e8094355fe6.
set -eu
derive=$1
coverage=archive-coverage-v263
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-numeral.XXXXXXXX")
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
    gzip -dc "$here/maintainer/numeral/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v259 archive-coverage-v261; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 2 .* open 2$' "$work/out"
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
    check 3 "$coverage" "$work/changed" "$(digest "$work/changed")"
    grep -q "^total $total .* open $total$" "$work/out"
    check 1 "$coverage" "$work/changed" "$pin"
}

change_definition() {
    sed "$2" "$work/defs" > "$work/edit"
    if cmp -s "$work/edit" "$work/defs"; then exit 1; fi
    printf '\000' >> "$work/edit"
    pack "$1" "$work/$1" >> "$work/edit"
    check 3 "$coverage" "$work/edit" "$(digest "$work/edit")"
    grep -q '^total 1 .* open 1$' "$work/out"
}

fixture claims 2 a801ee86a7d1d59b3f7d22b4975dd99764bc9b80bb7a196527c5c177f8cb7e1f \
    'numeral_call 2' \
    's/httparse/scanner/g;s/sf_hex_tail/sf_digits/g;s/sf_hex_value/sf_digit/g;s/x0_digits/x0_bytes/g;s/x0_ext/x0_extra/g;s/b3_n/b3_result/g;s/cr11/cr20/g'

tr '\000' '\037' < "$work/claims" | sed 's/(70 : Int), (102 : Int), (48 : Int)/(65 : Int), (98 : Int), (67 : Int)/g;s/(4080 : Int)/(2748 : Int)/g' | tr '\037' '\000' > "$work/alternate"
if cmp -s "$work/claims" "$work/alternate"; then exit 1; fi
positive "$work/alternate"
mutate 1 '$s/(4080 : Int)/(4081 : Int)/'
mutate 2 '/h31 :/s/(59 : Int)/(57 : Int)/'
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/h25 :/s/(3 : Int)/(2 : Int)/g'
mutate 2 '/h33 :/s/(0 : Int)/(-1 : Int)/'
reject_changes
change_definition 1 '141s/(87 : Int)/(88 : Int)/g'
change_definition 2 '144s/then (-1 : Int)/then (0 : Int)/'
echo 'Verified both numeral assertions with renaming and a new literal. Refused four statement edits and two changed equations.'
