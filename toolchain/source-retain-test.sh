#!/bin/sh
# Selected statements and original declarations from the independent
# percent_encoding archive 69b6b554cb70fd2cb5b27e59d08f2bbcf364237d3f09327f1d722a8d00ca264a.
set -eu
derive=$1
coverage=archive-coverage-v223
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-retain.XXXXXXXX")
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
    gzip -dc "$here/maintainer/retain/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v219 archive-coverage-v221; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 17 .* open 17$' "$work/out"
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

fixture claims 17 59e8b60faed916d0739c99fc91e09c859fde88146b216d9366c4ebc8b08aefcd \
    'retain_encoded 8 retain_decoded 5 retain_tile 2 retain_byte 2' \
    's/percent_encoding/component/g;s/sf_decodes/sf_read/g;s/sf_encodes/sf_write/g;s/x0_before/x0_first/g;s/x0_after/x0_second/g;s/x0_input/x0_data/g;s/b3_p/b3_position/g;s/b0_p/b0_position/g'

i=1
while [ "$i" -le "$total" ]; do
    mutate "$i" '$s/^  /  ¬(/;$s/$/)/'
    i=$((i+1))
done
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
# Reversing the positive length premise contradicts the nonnegative
# length guard. Both predecessor claims then follow by projection.
mutate 2 '/h10 :/s/>/</'
mutate 9 '/h8 :/s/>/</'
for version in 221 223; do
    check 0 "archive-coverage-v$version" "$work/changed" "$(digest "$work/changed")"
    grep -q "^total 2 .* projection 2 .* open 0$" "$work/out"
done
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/h6 :/s/≤/≥/'
mutate 2 '/h9 :/s/x0_input/x0_after/'
mutate 3 '/h9 :/s/x0_before/x0_after/'
mutate 4 '/h18 :/s/(1 : Int)/(2 : Int)/'
mutate 5 '/h8 :/s/x0_after/x0_before/'
mutate 6 '/h19 :/s/¬//'
mutate 7 '/h7 :/s/x0_after/x0_before/'
mutate 8 '/h8 :/s/x0_after/x0_before/'
mutate 9 '/h7 :/s/x0_input/x0_after/'
mutate 10 '/h7 :/s/x0_before/x0_after/'
mutate 11 '/h5 :/s/x0_after/x0_before/'
mutate 12 '/h6 :/s/x0_after/x0_before/'
mutate 13 '/h6 :/s/x0_after/x0_before/'
mutate 14 '/h4 :/s/x0_k </x0_k ≤/'
mutate 15 '/h5 :/s/x0_output/x0_input/'
mutate 16 '/h3 :/s/x0_k </x0_k ≤/'
mutate 17 '/h4 :/s/x0_output/x0_input/'
reject_changes
change_definition 1 '20s/(1 : Int)/(2 : Int)/'
change_definition 2 '31s/then True/then False/'
change_definition 3 '28s/(37 : Int)/(36 : Int)/'
change_definition 4 '14s/(128 : Int)/(127 : Int)/'
change_definition 5 '17s/(3 : Int)/(2 : Int)/'
change_definition 8 '25s/(55 : Int)/(87 : Int)/'
change_definition 9 '58s/then True/then False/'
change_definition 10 '55s/(0 : Int)/(1 : Int)/'
change_definition 11 '45s/(1 : Int)/(2 : Int)/'
change_definition 12 '42s/(3 : Int)/(2 : Int)/'
change_definition 16 '39s/37 : Int/38 : Int/'
change_definition 17 '36s/48 : Int/49 : Int/'
echo 'Verified 17 prefix and projection claims with renaming. Refused 34 changed statements and 12 changed equations.'
