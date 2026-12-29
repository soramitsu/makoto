#!/bin/sh
# Selected statements and original declarations from the independent
# httparse archive 82ddec12373e2898f8c51bf87a9ecb2409ec16929a5bb8b398c31e8094355fe6.
set -eu
derive=$1
coverage=archive-coverage-v251
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-cursor.XXXXXXXX")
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
    gzip -dc "$here/maintainer/cursor/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v247 archive-coverage-v249; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 10 .* open 10$' "$work/out"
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

fixture claims 10 8818c8132269c6fe123dd5bb44f7838c6290e0d409382ade69b64081ffec82d2 \
    'cursor_advance 4 cursor_preserved 5 cursor_recurrence 1' \
    's/httparse/scanner/g;s/sf_field_tail/sf_headers/g;s/x0_data/x0_bytes/g;s/x1_pos/x1_offset/g;s/x0_next/x0_stop/g;s/b1_i/b1_value/g;s/cr14/cr90/g'

i=1
while [ "$i" -le "$total" ]; do
    mutate "$i" '$s/^  /  ¬(/;$s/$/)/'
    i=$((i+1))
done
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/h122 :/s/(2 : Int)/(3 : Int)/'
mutate 2 '/h52 :/s/(15 : Int)/(14 : Int)/'
mutate 3 '/h54 :/s/(49 : Int)/(48 : Int)/'
mutate 4 '/h95 :/s/(128 : Int)/(127 : Int)/g'
mutate 5 '/h103 :/s/x1_cs/x1_ce/'
mutate 6 '/h53 :/s/cr20.f_start < cr20.f_stop/cr20.f_start ≤ cr20.f_stop/'
mutate 7 '/h30 :/s/x1_pos/x0_end/'
mutate 8 '/h124 :/s/t26_0/x1_pos/'
mutate 9 '/h48 :/s/t5_0/x0_first/'
mutate 10 '/h41 :/s/(2 : Int)/(1 : Int)/'
reject_changes
echo 'Verified ten loop and cursor claims with renaming. Refused twenty statement edits.'
