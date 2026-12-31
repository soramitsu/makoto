#!/bin/sh
# A subset of the independent Itoa export_identity_inventory archive
# 0dd5ade18a213dc9136c5205fe4cf229e063ce182c542fbba0b1c4e30eba1fbf.
# Keep the complete declaration block and original order.
set -eu
derive=$1
coverage=archive-coverage-v195
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-digit-contract.XXXXXXXX")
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
    gzip -dc "$here/maintainer/digit-contract/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v191 archive-coverage-v193; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 83 .* open 83$' "$work/out"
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

fixture claims 83 86ce234c79aeb74e9619b3d2822ee0ef8b3f339b1557bf56c35856148fa59ca0 \
    'magnitude_sign 6 magnitude_split 3 decimal_step 7 magnitude_size 14 decimal_suffix 12 decimal_write 3 decimal_sign 12 decimal_capacity 5 decimal_magnitude 6 decimal_literal 15' \
    's/itoa::/renamed::/g;s/m_itoa/m_render/g;s/sf_formatted/sf_signed/g;s/sf_short/sf_insufficient/g;s/sf_wide/sf_pair/g;s/sf_digits/sf_count/g;s/sf_decimal/sf_range/g;s/x0_n/x0_value/g;s/x0_hi/x0_top/g;s/x0_lo/x0_bottom/g;s/x0_at/x0_start/g;s/x0_after/x0_next/g;s/x0_before/x0_prior/g;s/x0_end/x0_stop/g;s/b4_i/b4_pos/g;s/b0_e/b0_limit/g;s/b1_e/b1_limit/g;s/b2_i/b2_index/g;s/b0_chain/b0_left/g;s/b1_chain/b1_right/g'

# Each original record gets a new conclusion, retaining its ID. In
# the two impossible branches even False follows from the premises.
# The controls there check rejection of a different unsupported claim.
mutate 1 '$s/≥/</'
mutate 2 '$s/≥/</'
mutate 3 '$s/(10 : Int)/(9 : Int)/'
mutate 4 '$s/(10 : Int)/(9 : Int)/'
mutate 5 '$s/(10 : Int)/(9 : Int)/'
mutate 6 '$s/(1 : Int)/(2 : Int)/'
mutate 7 '$s/(1 : Int)/(2 : Int)/'
mutate 8 '$s/(48 : Int)/(49 : Int)/'
mutate 9 '$s/(1 : Int)/(2 : Int)/'
mutate 10 '$s/(1 : Int)/(2 : Int)/'
mutate 11 '$s/(1 : Int)/(2 : Int)/'
mutate 12 '$s/x0_end/(x0_end + (1 : Int))/'
mutate 13 '$s/(1 : Int)/(2 : Int)/'
mutate 14 '$s/(1 : Int)/(2 : Int)/'
mutate 15 '$s/(1 : Int)/(2 : Int)/'
mutate 16 '$s/99999999999999999999999999999999999999/1/'
mutate 17 '$s/99999999999999999999999999999999999999/1/'
mutate 18 '$s/≥/</'
mutate 19 '$s/(38 : Int)/(37 : Int)/'
mutate 20 '$s/≥/</'
mutate 21 '$s/≥/</'
mutate 22 '$s/(1 : Int)/(2 : Int)/'
mutate 23 '$s/(1 : Int)/(2 : Int)/'
mutate 24 '$s/(39 : Int)/(38 : Int)/'
mutate 25 '$s/(1 : Int)/(2 : Int)/'
mutate 26 '$s/≥/</'
mutate 27 '$s/(1 : Int)/(2 : Int)/'
mutate 28 '$s/(1 : Int)/(2 : Int)/'
mutate 29 '$s/(1 : Int)/(2 : Int)/'
mutate 30 '$s/(48 : Int)/(49 : Int)/'
mutate 31 '$s/(48 : Int)/(49 : Int)/'
mutate 32 '$s/(1 : Int)/(2 : Int)/'
mutate 33 '$s/(1 : Int)/(2 : Int)/'
mutate 34 '$s/(1 : Int)/(2 : Int)/'
mutate 35 '$s/(1 : Int)/(2 : Int)/'
mutate 36 '$s/get x0_b b4_i/get x0_b x0_end/'
mutate 37 '$s/≥/</'
mutate 38 '$s/(1 : Int)/(0 : Int)/'
mutate 39 '$s/(1 : Int)/(0 : Int)/'
mutate 40 '$s/(0 : Int)/(1 : Int)/'
mutate 41 '$s/≥/</'
mutate 42 '$s/(1 : Int)/(0 : Int)/'
mutate 43 '$s/(1 : Int)/(0 : Int)/'
mutate 44 '$s/(1 : Int) < b1_e/(2 : Int) < b1_e/'
mutate 45 '$s/(0 : Int)/(1 : Int)/'
mutate 46 '$s/(0 : Int)/(1 : Int)/'
mutate 47 '$s/get x0_out b2_i/get x0_before b2_i/'
mutate 48 '$s/False/(1 : Int) = (0 : Int)/'
mutate 49 '$s/some x0_size/some (x0_size + (1 : Int))/'
mutate 50 '$s/≥/</'
mutate 51 '$s/(1 : Int)/(0 : Int)/'
mutate 52 '$s/(0 : Int)/(1 : Int)/'
mutate 53 '$s/(0 : Int)/(1 : Int)/'
mutate 54 '$s/(0 : Int)/(1 : Int)/'
mutate 55 '$s/(0 : Int)/(1 : Int)/'
mutate 56 '$s/≥/</'
mutate 57 '$s/(1 : Int)/(0 : Int)/'
mutate 58 '$s/(1 : Int)/(0 : Int)/'
mutate 59 '$s/≥/</'
mutate 60 '$s/(1 : Int)/(0 : Int)/'
mutate 61 '$s/(1 : Int)/(0 : Int)/'
mutate 62 '$s/False/(1 : Int) = (0 : Int)/'
mutate 63 '$s/(none : Option Int)/(some (1 : Int))/'
mutate 64 '$s/≥/</'
mutate 65 '$s/≥/</'
mutate 66 '$s/≥/</'
mutate 67 '$s/≤/>/'
mutate 68 '$s/>/</'
mutate 69 '$s/18446744073709551615/18446744073709551614/g'
mutate 70 '$s/-9223372036854775808/-9223372036854775807/'
mutate 71 '$s/(40 : Int)/(41 : Int)/g'
mutate 72 '$s/17014118346046923173168730371588410572/17014118346046923173168730371588410573/'
mutate 73 '$s/17014118346046923173168730371588410572/17014118346046923173168730371588410573/'
mutate 74 '$s/-9223372036854775808/-9223372036854775807/'
mutate 75 '$s/(39 : Int)/(40 : Int)/g'
mutate 76 '$s/34028236692093846346337460743176821145/34028236692093846346337460743176821144/'
mutate 77 '$s/34028236692093846346337460743176821145/34028236692093846346337460743176821144/'
mutate 78 '$s/18446744073709551615/18446744073709551614/g'
mutate 79 '$s/-9223372036854775808/-9223372036854775807/'
mutate 80 '$s/(48 : Int)/(49 : Int)/g'
mutate 81 '$s/(57 : Int)/(55 : Int)/g'
mutate 82 '$s/(42 : Int)/(43 : Int)/g'
mutate 83 '$s/(-1 : Int)/(-2 : Int)/g'
reject_changes

# Retain the conclusions and alter guard direction, limbs, alias
# links, quantified indices, sign branches and exact byte positions.
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '5s/</>/'
mutate 3 '3s/x0_hi %/x0_lo %/'
mutate 6 '3s/≥/</'
mutate 8 '5s/x0_before/x0_after/'
mutate 12 '8s/x0_before/x0_after/'
mutate 13 '7s/(48 : Int)/(47 : Int)/'
mutate 15 '2s/x0_n ≤ x0_max/x0_n ≥ x0_max/'
mutate 16 '2s/x0_hi ≤/x0_hi ≥/'
mutate 26 '3s/(10 : Int)/(9 : Int)/'
mutate 27 '4s/≥/</'
mutate 36 '12s/(1 : Int)/(2 : Int)/'
mutate 38 '10s/</>/'
mutate 42 '16s/some b1_e/some x0_size/'
mutate 45 '9s/x0_expected/x0_out/g'
mutate 47 '22s/(1 : Int)/(2 : Int)/'
mutate 48 '15s/false/true/'
mutate 49 '28s/b2_i </b2_i >/'
mutate 51 '17s/(10 : Int)/(11 : Int)/'
mutate 54 '19s/true/false/'
mutate 55 '21s/(-x0_hi)/x0_hi/'
mutate 62 '6s/) < (Makoto.Seq.len x0_expected/) = (Makoto.Seq.len x0_expected/'
mutate 63 '17s/False/True/'
mutate 64 '5s/(0 : Int)/(-1 : Int)/'
mutate 68 '12s/false/true/'
mutate 69 '$s/18446744073709551615/18446744073709551616/'
mutate 72 '$s/4294967296/4294967295/'
mutate 73 '$s/if true/if false/'
mutate 74 '$s/-9223372036854775808/9223372036854775808/'
mutate 77 '$s/(39 : Int)/(38 : Int)/'
mutate 79 '$s/[(]45 : Int[)]/(44 : Int)/g'
mutate 80 's/(45 : Int), (48 : Int)/(46 : Int), (48 : Int)/g'
mutate 81 's/(20 : Nat)/(19 : Nat)/g'
mutate 82 's/some (3 : Int)/some (2 : Int)/g'
mutate 83 's/18446744073709551615/18446744073709551616/g'
total=34
reject_changes

# Keep the statements fixed while changing referenced definitions.
change_definition 3 '32s/4294967296/4294967295/'
change_definition 6 '16s/< (10 : Int)/< (11 : Int)/'
change_definition 9 '21s/48 : Int/49 : Int/'
change_definition 12 '21s/255 : Int/127 : Int/'
change_definition 13 '21s/x0_n %/x0_end %/'
change_definition 14 '16s/\/ (10 : Int)/\/ (9 : Int)/'
change_definition 24 '15,19p'
change_definition 38 '25,26s/x0_n/x0_at/g'
change_definition 42 '26s/45 : Int/46 : Int/'
change_definition 48 '29s/x0_length </x0_length ≤/'
change_definition 51 '20,24p'
change_definition 54 '26s/sf_decimal/sf_other/'
change_definition 74 '32s/+ x0_low/- x0_low/'
change_definition 80 '21s/sf_decimal/sf_other/'
change_definition 81 '26s/45 : Int/44 : Int/'
change_definition 83 '31,33p'

echo "Digit counts, signed widths, limb division and decimal output checked with $coverage."
