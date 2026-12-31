#!/bin/sh
# A subset of the independent X25519 Dalek export_identity_inventory archive
# 74cf23d19de3fdaff13ac84222eb485a8708f49bad91884ba37f5696207c229b.
# Keep the complete declaration block and original order.
set -eu
derive=$1
coverage=archive-coverage-v205
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-byte-fold.XXXXXXXX")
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
    gzip -dc "$here/maintainer/byte-fold/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v201 archive-coverage-v203; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 3 .* open 3$' "$work/out"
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

fixture claims 3 23afba795f86800e848f76223f01bc70fbe79a4f9d8f2e2f2ba1c2b59bf4f2fe \
    'byte_fold_entry 1 byte_fold_update 1 byte_copy_exit 1' \
    's/x25519_dalek::store_shared/array::copy/g;s/m_x25519_dalek/m_array/g;s/sf_gathered/sf_accumulated/g;s/x0_bytes/x0_data/g;s/x0_count/x0_used/g;s/x0_shared/x0_src/g;s/x0_out/x0_dst/g;s/x1_out/x1_dst/g;s/x2_out/x2_dst/g;s/x0_any/x0_mask/g;s/x1_any/x1_mask/g;s/x2_any/x2_mask/g;s/x0_i/x0_cursor/g;s/x1_i/x1_cursor/g;s/x2_i/x2_cursor/g;s/b0_j/b0_pos/g'

# The common extent comes from the refinement, not the example.
# Leave declarations intact and change all three statements together.
for length in 7 257; do
    cat "$work/defs" > "$work/width$length"
    printf '\000' >> "$work/width$length"
    for i in 1 2 3; do
        sed "s/(32 : Int)/($length : Int)/g" "$work/$i" > "$work/other"
        pack "$i" "$work/other" >> "$work/width$length"
    done
    positive "$work/width$length"
done

# Compare the claimed accumulator and the returned list.
mutate 1 '$s/ = / ≠ /'
mutate 2 '$s/ = / ≠ /'
mutate 3 '$s/ = / ≠ /'
reject_changes

reset() {
    cat "$work/defs" > "$work/changed"
    printf '\000' >> "$work/changed"
    total=3
}

# Change the initialization, bitwise operation and loop exit test.
reset
mutate 1 '4s/(0 : Int)/(1 : Int)/'
mutate 2 '33s/Makoto.bor/Makoto.bxor/'
mutate 3 '15s/false/true/'
reject_changes

# Check changed cursor, recursive operand and copied prefix.
reset
mutate 1 '6s/(0 : Int)/(1 : Int)/'
mutate 2 '39s/(1 : Int)/(2 : Int)/'
mutate 3 '12s/x0_shared/x0_out/'
reject_changes

# Change only one length or guard in the proof.
reset
mutate 2 '14s/(32 : Int)/(33 : Int)/'
mutate 3 '8s/(32 : Int)/(33 : Int)/g'
total=2
reject_changes

# Bind the actual recursive equation and reject shadowed names.
change_definition 1 '20s/then (0 : Int)/then (1 : Int)/'
change_definition 1 '19,22p'
change_definition 1 '20s/x0_count ≤ (0 : Int)/x0_count < (0 : Int)/'
change_definition 2 '20s/Makoto.bor/Makoto.band/'
change_definition 2 '20s/(8 : Nat)/(16 : Nat)/'
change_definition 2 '20s/x0_count - (1 : Int)/x0_count - (2 : Int)/'
change_definition 2 '20s/sf_gathered/sf_other/'
change_definition 2 '21s/(1 : Int)/(2 : Int)/'

echo "Byte OR accumulation, copy extent and alternate names checked with $coverage."
