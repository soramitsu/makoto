#!/bin/sh
# A subset of the independent Memchr export_identity_inventory archive
# 09068b86024251be4b09327cf1d31cb7fcad2519da053c3678af275e61999b54.
# Keep the complete declaration block and original order.
set -eu
derive=$1
coverage=archive-coverage-v199
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-seek-contract.XXXXXXXX")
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
    gzip -dc "$here/maintainer/seek-contract/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v195 archive-coverage-v197; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 79 .* open 79$' "$work/out"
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

fixture claims 79 5bdb2f0c9a18ffbc5d5d481dac4e8ce7056f5bd7760dac86b6f6649f26d72cb1 \
    'seek_span 7 seek_byte 18 seek_position 8 seek_wrapper 8 seek_scan 4 seek_loop 10 seek_example 9 seek_alias 6 seek_exclude 8 seek_result 1' \
    's/memchr::/probe::/g;s/m_memchr/m_probe/g;s/sf_agree/sf_check/g;s/sf_occurs_at/sf_found/g;s/x0_data/x0_bytes/g;s/x0_at/x0_index/g;s/x0_needle/x0_target/g;s/x0_left/x0_count/g;s/x0_from/x0_first/g;s/x0_m/x0_pos/g;s/x0_r/x0_result/g;s/b0_k/b0_pos/g;s/b1_k/b1_hit/g;s/b4_k/b4_value/g;s/b0_p/b0_left/g;s/b1_p/b1_right/g;s/b2_p/b2_test/g;s/b3_p/b3_next/g;s/b0_j/b0_start/g;s/b1_j/b1_mid/g;s/b2_j/b2_end/g;s/b3_j/b3_query/g'

# Alter every conclusion, retaining its ID. In incompatible branches
# the mutations test refusal of a different unsupported conclusion.
mutate 1 '$s/x0_left - (1 : Int)/x0_left - (2 : Int)/'
mutate 2 '$s/¬//'
mutate 3 '$s/x0_data x0_m/x0_data (x0_m + (1 : Int))/'
mutate 4 '$s/x0_data x0_m/x0_data (x0_m + (1 : Int))/'
mutate 5 '$s/some x0_m/some (x0_m + (1 : Int))/'
mutate 6 '$s/x0_data x0_m/x0_data (x0_m + (1 : Int))/'
mutate 7 '$s/x0_data x0_m/x0_data (x0_m + (1 : Int))/'
mutate 8 '$s/some x0_m/some (x0_m + (1 : Int))/'
mutate 9 '$s/x0_data x0_m/x0_data (x0_m + (1 : Int))/'
mutate 10 '$s/x0_data x0_m/x0_data (x0_m + (1 : Int))/'
mutate 11 '$s/some x0_m/some (x0_m + (1 : Int))/'
mutate 12 '$s/x0_data x0_m/x0_data (x0_m + (1 : Int))/'
mutate 13 '$s/x0_data x0_m/x0_data (x0_m + (1 : Int))/'
mutate 14 '$s/some x0_m/some (x0_m + (1 : Int))/'
mutate 15 '$s/x0_data x0_m/x0_data (x0_m + (1 : Int))/'
mutate 16 '$s/x0_data x0_m/x0_data (x0_m + (1 : Int))/'
mutate 17 '$s/some x0_m/some (x0_m + (1 : Int))/'
mutate 18 '$s/x0_data x0_m/x0_data (x0_m + (1 : Int))/'
mutate 19 '$s/x0_data x0_m/x0_data (x0_m + (1 : Int))/'
mutate 20 '$s/some x0_m/some (x0_m + (1 : Int))/'
mutate 21 '$s/¬//'
mutate 22 '$s/x0_m/(x0_m + (1 : Int))/'
mutate 23 '$s/¬//'
mutate 24 '$s/some x0_m/some (x0_m + (1 : Int))/'
mutate 25 '$s/x0_m/(x0_m + (1 : Int))/'
mutate 26 '$s/¬//'
mutate 27 '$s/¬//'
mutate 28 '$s/some x0_m/some (x0_m + (1 : Int))/'
mutate 29 '$s/¬//'
mutate 30 '$s/¬//'
mutate 31 '$s/≤/>/'
mutate 32 '$s/(none : Option Int)/(some (0 : Int))/'
mutate 33 '$s/b0_k </b0_k >/'
mutate 34 '$s/b0_k </b0_k >/'
mutate 35 '$s/b0_k </b0_k >/'
mutate 36 '$s/b0_k </b0_k >/'
mutate 37 '$s/b0_k </b0_k >/'
mutate 38 '$s/b0_k </b0_k >/'
mutate 39 '$s/x0_data x0_needle/x0_needle x0_data/g'
mutate 40 '$s/x0_data x0_needle/x0_needle x0_data/g'
mutate 41 '$s/b0_k </b0_k >/'
mutate 42 '$s/ ≠ / = /g'
mutate 43 '$s/b0_k </b0_k >/'
mutate 44 '$s/ ≠ / = /g'
mutate 45 '$s/true = true/true = false/'
mutate 46 '$s/x0_data x0_needle/x0_needle x0_data/g'
mutate 47 '$s/¬//'
mutate 48 '$s/x0_data x0_needle/x0_needle x0_data/g'
mutate 49 '$s/x0_data x0_needle/x0_needle x0_data/g'
mutate 50 '$s/x0_data x0_needle/x0_needle x0_data/g'
mutate 51 '$s/x0_data x0_needle/x0_needle x0_data/g'
mutate 52 '$s/¬//'
mutate 53 '$s/¬//'
mutate 54 '$s/x0_data x0_needle/x0_needle x0_data/g'
mutate 55 '$s/x0_data x0_needle/x0_needle x0_data/g'
mutate 56 '$s/(255 : Int)/(0 : Int)/'
mutate 57 '$s/b1_k </b1_k >/'
mutate 58 '$s/(255 : Int)/(0 : Int)/'
mutate 59 '$s/b1_k </b1_k >/'
mutate 60 '$s/b1_k </b1_k >/'
mutate 61 '$s/(2 : Int)/(0 : Int)/'
mutate 62 '$s/b1_k </b1_k >/'
mutate 63 '$s/(3 : Int)/(2 : Int)/'
mutate 64 '$s/x0_g = (none : Option Int)/x0_g = (some (1 : Int))/'
mutate 65 '$s/x0_repeated/x0_absent/g'
mutate 66 '$s/(4 : Int)/(3 : Int)/'
mutate 67 '$s/x0_data/x0_absent/g'
mutate 68 '$s/(4 : Int)/(5 : Int)/'
mutate 69 '$s/x0_data/x0_absent/g'
mutate 70 '$s/x0_absent/x0_repeated/g'
mutate 71 '$s/x0_absent/x0_repeated/g'
mutate 72 '$s/x0_absent/x0_repeated/g'
mutate 73 '$s/x0_absent/x0_repeated/g'
mutate 74 '$s/x0_absent/x0_repeated/g'
mutate 75 '$s/x0_absent/x0_repeated/g'
mutate 76 '$s/x0_absent/x0_repeated/g'
mutate 77 '$s/x0_empty/x0_absent/g'
mutate 78 '$s/x0_empty/x0_absent/g'
mutate 79 '$s/(99 : Int)/(98 : Int)/'
reject_changes

# Preserve the conclusion and change a cursor, alias, comparison,
# quantified range, overlap, byte or scratch-space initializer.
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '4s/(1 : Int)/(0 : Int)/'
mutate 2 '5s/< x0_hi/≤ x0_hi/'
mutate 3 '13s/>/=/'
mutate 4 '9s/false/true/'
mutate 5 '7s/(0 : Int)/(1 : Int)/'
mutate 6 '12s/</=/'
mutate 8 '7s/(1 : Int)/(2 : Int)/'
mutate 11 '8s/(0 : Int)/(1 : Int)/'
mutate 14 '8s/(1 : Int)/(2 : Int)/'
mutate 17 '9s/(0 : Int)/(1 : Int)/'
mutate 20 '9s/(1 : Int)/(2 : Int)/'
mutate 21 '13s/</=/'
mutate 22 '14s/>/=/'
mutate 23 '10s/false/true/'
mutate 24 '8s/(0 : Int)/(1 : Int)/'
mutate 25 '13s/</=/'
mutate 26 '14s/>/=/'
mutate 27 '10s/false/true/'
mutate 28 '8s/(1 : Int)/(2 : Int)/'
mutate 29 '6s/¬//'
mutate 30 '4s/>/=/'
mutate 31 '8s/some b4_k/some (0 : Int)/'
mutate 32 '5s/(0 : Int)/(1 : Int)/'
mutate 33 '6s/ = cr[0-9]*/ = (none : Option Int)/'
mutate 36 '5s/(1 : Int)/(2 : Int)/'
mutate 39 '9s/ = cr[0-9]*/ = (none : Option Int)/'
mutate 41 '33s/true/false/'
mutate 42 '14s/false/true/'
mutate 43 '13s/(1 : Int)/(2 : Int)/'
mutate 44 '12s/false/true/'
mutate 45 '14s/false/true/'
mutate 46 '9s/true/false/'
mutate 47 '25s/false/true/'
mutate 48 '25s/true/false/'
mutate 49 '22s/false/true/'
mutate 51 '18s/true/false/'
mutate 52 '18s/false/true/'
mutate 53 '30s/false/true/'
mutate 54 '30s/true/false/'
mutate 55 '25s/false/true/'
mutate 56 '2s/(0 : Int)/(255 : Int)/'
mutate 57 '6s/ = cr[0-9]*/ = (none : Option Int)/'
mutate 58 '2s/(0 : Int)\]/(255 : Int)]/'
mutate 59 '11s/ = cr[0-9]*/ = (none : Option Int)/'
mutate 60 '21s/ = cr[0-9]*/ = (none : Option Int)/'
mutate 61 '2s/(0 : Int)/(2 : Int)/'
mutate 62 '26s/ = cr[0-9]*/ = (none : Option Int)/'
mutate 63 '2s/(2 : Int)/(3 : Int)/'
mutate 64 '2s/(1 : Int)/(7 : Int)/'
mutate 65 '20s/ = cr[0-9]*/ = (none : Option Int)/'
mutate 66 '2s/(99 : Int)/(98 : Int)/'
mutate 67 '29s/ = cr[0-9]*/ = (none : Option Int)/'
mutate 68 '6s/(99 : Int)/(98 : Int)/'
mutate 69 '38s/ = cr[0-9]*/ = (none : Option Int)/'
mutate 70 '8s/(99 : Int), (98 : Int)/(98 : Int), (97 : Int)/'
mutate 75 '8s/(99 : Int), (98 : Int)/(98 : Int), (97 : Int)/'
mutate 76 '47s/ = cr[0-9]*/ = (some (1 : Int))/'
mutate 77 '56s/ = cr[0-9]*/ = (none : Option Int)/'
mutate 78 '65s/ = cr[0-9]*/ = (none : Option Int)/'
mutate 79 '12s/(99 : Int)/(98 : Int)/'
total=60
reject_changes

# Keep the statement and change the domain or defining equation.
change_definition 1 '8s/(255 : Int)/(127 : Int)/'
change_definition 1 '8s/x0_left - (1 : Int)/x0_left - (2 : Int)/'
change_definition 1 '7,11p'
change_definition 2 '13s/x0_at +/x0_at -/'
change_definition 21 '12,14p'
change_definition 24 '13s/sf_agree/sf_other/'
change_definition 31 '13s/≤/</g'
change_definition 39 '8s/x0_data x0_at/x0_data x0_from/'
change_definition 45 '8s/then True/then False/'
change_definition 45 '7,9s/x0_left/x0_from/g'
change_definition 48 '8s/x0_at + (1 : Int)/x0_at + (2 : Int)/'
change_definition 55 '8s/sf_agree/sf_altered/'
change_definition 65 '12s/List Int/Int/'
change_definition 66 '13s/x0_data/x0_needle/'
change_definition 68 '8s/x0_from + (1 : Int)/x0_from + (2 : Int)/'
change_definition 75 '8s/else False/else True/g'
change_definition 79 '13s/≤/</g'

echo "Byte and substring intervals, overlap and empty needles checked with $coverage."
