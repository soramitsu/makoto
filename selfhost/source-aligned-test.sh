#!/bin/sh
# Selected statements and original declarations from the independent
# iroha_pasta archive 9517f311da775798957ded53513029d45a7b52249028aa75dbc8e983c743c954.
set -eu
derive=$1
coverage=archive-coverage-v275
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-aligned.XXXXXXXX")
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
    gzip -dc "$here/maintainer/aligned/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v271 archive-coverage-v273; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 6 .* open 6$' "$work/out"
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

fixture claims 6 5049d79efebf3b6939f040078604f811f885c05b9dd280263de61a5c9063e4b1 \
    'aligned_byte 1 aligned_option 1 aligned_exclusion 4' \
    's/pasta_field/lists/g;s/sf_words_zero/sf_empty/g;s/x0_x/x0_array/g;s/x0_odd/x0_bit/g;s/x0_w/x0_items/g;s/x0_bytes/x0_input/g'
i=1
while [ "$i" -le 6 ]; do
    mutate "$i" '$s/^  /  ¬(/;$s/$/)/'
    i=$((i+1))
done
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/h31 :/s/(8 : Int)/(24 : Int)/'
mutate 2 '/h18 :/s/false/true/'
mutate 3 '/h9 :/s/false/true/'
mutate 4 '/h6 :/s/(0 : Int)/(1 : Int)/'
mutate 5 '/h9 :/s/false/true/'
mutate 6 '/h8 :/s/decide (x0_x =/decide (x0_x ≠/'
reject_changes
change_definition 3 '86s/(7 : Int)/(6 : Int)/'
change_definition 4 '86s/(0 : Int)/(1 : Int)/g'
change_definition 5 '86s/(7 : Int)/(5 : Int)/'
change_definition 6 '85,86p'
echo 'Verified a byte shift and five option claims. Refused twelve statement edits and four declaration changes.'
