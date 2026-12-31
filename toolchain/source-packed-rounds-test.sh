#!/bin/sh
# Selected statements and original declarations from the independent
# SM4 archive 1d1b709db394a657798e8f9d931a086e308c1a784d3e58e267e3ee46795b95d6.
set -eu
derive=$1
coverage=archive-coverage-v191
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-packed-rounds.XXXXXXXX")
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
    grep -q ' aggregate_equal 1 ' "$work/out"
    grep -q " $labels " "$work/out"
    grep -q ' packed_scan 2 packed_transform 1 packed_exit 1 packed_schedule_example 2 packed_block_example 4 ' "$work/out"
}

pack() {
    printf '%s\000%s\000' "$(cat "$work/key$1")" "$(cat "$2")"
}

fixture() {
    total=$2
    pin=$3
    labels=$4
    gzip -dc "$here/maintainer/packed-rounds/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v183 archive-coverage-v189; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 20 .* aggregate_equal 1 .* open 19$' "$work/out"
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

fixture claims 20 eaf975f904c8ffc65d028607412a6cef3a9b003183416b996b92d0f4f12962a0 \
    'packed_result 4 packed_entry 2 packed_expand 1 packed_copy 2' \
    's/sm4_block::/changed::/g;s/m_sm4_block/m_packed/g;s/sf_loaded/sf_load/g;s/sf_scanned/sf_rows/g;s/sf_substituted/sf_single/g;s/sf_nonlinear/sf_mapped/g;s/sf_rotated/sf_shifted/g;s/sf_constant/sf_count/g;s/sf_expanded/sf_schedule/g;s/sf_round_keys/sf_select/g;s/sf_transformed/sf_steps/g;s/sf_encoded/sf_bytes/g;s/x0_key/x0_src/g;s/x0_block/x0_data/g;s/x0_reverse/x0_order/g;s/x1_packed/x1_masked/g;s/b3_equal/b3_same/g;s/b4_round/b4_index/g;s/b6_next/b6_new/g'

# Change all 20 conclusions. The second example now writes the
# original final word, so the disequality becomes false. Reversing
# the polarity of the fourth and sixth also makes them false.
mutate 1 '$s/= (36 : Int)/= (35 : Int)/'
mutate 2 '$s/= (32 : Int)/= (31 : Int)/'
mutate 3 '$s/= (4 : Int)/= (3 : Int)/'
mutate 4 '$s/= (16 : Int)/= (15 : Int)/'
mutate 5 '$s/x0_i/(1 : Int)/'
mutate 6 '$s/x2_i/x1_i/'
mutate 7 '$s/x5_i/x4_i/'
mutate 8 '$s/x2_row/x1_row/'
mutate 9 '$s/x0_byte/(0 : Int)/'
mutate 10 '$s/x0_word/(0 : Int)/'
mutate 11 '$s/x0_i/(1 : Int)/'
mutate 12 '$s/x2_i/x1_i/'
mutate 13 '$s/x5_i/x4_i/'
mutate 14 '$s/(32 : Int)/(31 : Int)/'
mutate 15 's/4045506297/4045506298/'
mutate 16 's/2435096595/2435096594/'
mutate 17 's/104 : Int/105 : Int/'
mutate 18 's/^¬(//;s/)$//'
mutate 19 's/(1 : Int)/(2 : Int)/'
mutate 20 's/^¬(//;s/)$//'
reject_changes

# Alter the premises independently, then check malformed literal
# syntax and unsupported counts on both comparison polarities.
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '3s/32 : Int/34 : Int/'
mutate 2 '3s/32 : Int/34 : Int/'
mutate 3 '4s/32 : Int/34 : Int/'
mutate 4 '3s/16 : Int/18 : Int/'
mutate 5 '11s/2746333894/2746333895/'
mutate 6 '101s/13 : Int/14 : Int/'
mutate 7 '66s/4 : Int/3 : Int/'
mutate 8 '35s/13203957953086460118/13203957953086460119/'
mutate 9 '22s/false/true/'
mutate 10 '12s/16777216/65536/'
mutate 11 '20s/12 : Int/8 : Int/'
mutate 12 '36s/31 : Int/30 : Int/'
mutate 13 '52s/3 : Int/2 : Int/'
mutate 14 '46s/false/true/'
mutate 15 's/4045506297/04045506297/'
mutate 16 's/(31 : Int) (2435096595/(32 : Int) (2435096595/'
mutate 17 's/false (32 : Int)/false (31 : Int)/'
mutate 18 's/(16 : Int)))$/(15 : Int)))/'
mutate 19 's/true (32 : Int)/true (31 : Int)/'
mutate 20 's/104 : Int/256 : Int/'
reject_changes

# The full declaration chain is required for the closed evaluations.
# Test malformed domains, duplicate definitions, altered table entries,
# rotation widths, mutable indices and changed recursive calls.
change_definition 1 '28s/36 : Nat/35 : Nat/'
change_definition 2 '33s/32 : Nat/31 : Nat/'
change_definition 3 '8s/false/true/'
change_definition 4 '43s/16 : Nat/15 : Nat/'
change_definition 5 '28s/2746333894/2746333895/'
change_definition 6 '28s/13 : Int/14 : Int/'
change_definition 7 '33s/3 : Int/2 : Int/'
change_definition 8 '11s/2147483648/1073741824/'
change_definition 9 '16s/7 : Int/6 : Int/'
change_definition 10 '19s/16777216/8388608/'
change_definition 11 '38s/12 : Int/8 : Int/'
change_definition 12 '38s/24 : Int/25 : Int/'
change_definition 13 '43s/256 : Int/255 : Int/'
change_definition 15 '8s/16777216/8388608/'
change_definition 15 '11s/13203957953086460118/13203957953086460119/'
change_definition 15 '16s/7 : Int/6 : Int/'
change_definition 15 '19s/16777216/8388608/'
change_definition 15 '22s/false/true/'
change_definition 15 '25s/28 : Int/29 : Int/'
change_definition 15 '28s/13 : Int/14 : Int/'
change_definition 15 '33s/3 : Int/2 : Int/'
change_definition 16 '11s/2147483648/1073741824/'
change_definition 17 '38s/24 : Int/25 : Int/'
change_definition 18 '43s/256 : Int/255 : Int/'
change_definition 19 '10,14p'
change_definition 20 '38s/sf_transformed/sf_other/'

echo "Packed word and byte recurrences, literal vectors and mutations checked with $coverage."
