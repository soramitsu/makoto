#!/bin/sh
# Selected statements and original declarations from the independent
# httparse archive 82ddec12373e2898f8c51bf87a9ecb2409ec16929a5bb8b398c31e8094355fe6.
set -eu
derive=$1
coverage=archive-coverage-v235
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-nibble.XXXXXXXX")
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
    gzip -dc "$here/maintainer/nibble/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v231 archive-coverage-v233; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 15 .* open 15$' "$work/out"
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

fixture claims 15 9038fe590647b183bef2b7757de641e1b50cd1eaa75f8ac5e4b03c094fd6c3c0 \
    'nibble_step 15' \
    's/httparse/parser/g;s/sf_hex_value/sf_digit/g;s/x1_n/x1_prior/g;s/x2_n/x2_next/g;s/x1_i/x1_index/g;s/x2_i/x2_cursor/g;s/b0_n/b0_value/g;s/cr19/cr72/g'

i=1
while [ "$i" -le "$total" ]; do
    mutate "$i" '$s/^  /  ¬(/;$s/$/)/'
    i=$((i+1))
done
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
# Substituting the initial position (zero) makes the new position
# one. The first digit bound already in scope then implies this
# weaker bound. Both profiles should find the projection.
mutate 11 '/h66 :/s/x1_i/x0_i/'
for version in 233 235; do
    check 0 "archive-coverage-v$version" "$work/changed" "$(digest "$work/changed")"
    grep -q "^total 1 .* projection 1 .* open 0$" "$work/out"
done
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/h27 :/s/x1_n/x0_n/'
mutate 2 '/h51 :/s/15 : Int/16 : Int/'
mutate 3 '/h52 :/s/cr19/t10_0/'
mutate 4 '/h53 :/s/(Option.isSome t10_0)/true/'
mutate 5 '/h54 :/s/(some x0_v)/t10_0/'
mutate 6 '/h56 :/s/x0_v/t11_0/'
mutate 7 '/h58 :/s/t11_0/x0_d/'
mutate 8 '/h60 :/s/16 : Int/17 : Int/'
mutate 9 '/h62 :/s/x0_d/t13_0/'
mutate 10 '/h64 :/s/t14_0/x2_n/'
mutate 11 '/h66 :/s/x1_i/t15_0/'
mutate 12 '/h68 :/s/1 : Int/0 : Int/'
mutate 13 '/h70 :/s/t16_0/x2_i/'
mutate 14 '/h40 :/s/x1_n/x0_n/'
mutate 15 '/h41 :/s/x1_i/x2_i/'
reject_changes
echo 'Verified 15 hexadecimal loop bounds with renamed binders. Refused 30 changed statements.'
