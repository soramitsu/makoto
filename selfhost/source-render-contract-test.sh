#!/bin/sh
# A subset of the independent Itoa export_identity_inventory archive
# 0dd5ade18a213dc9136c5205fe4cf229e063ce182c542fbba0b1c4e30eba1fbf.
# Keep the complete declaration block and original order.
set -eu
derive=$1
coverage=archive-coverage-v197
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-render-contract.XXXXXXXX")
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
    gzip -dc "$here/maintainer/render-contract/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v193 archive-coverage-v195; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 48 .* open 48$' "$work/out"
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

fixture claims 48 c33b2e5a16e780540463149aba8aba0ab853522c9f724eb4d351091fc141338f \
    'render_wrapper 8 render_division 3 render_unit 6 render_limit 3 render_append 7 render_sign 6 render_mark 5 render_exact 2 render_alias 5 render_exhausted 3' \
    's/itoa::/renamed::/g;s/m_itoa/m_render/g;s/sf_formatted/sf_signed/g;s/sf_short/sf_insufficient/g;s/sf_wide/sf_pair/g;s/sf_digits/sf_count/g;s/sf_decimal/sf_range/g;s/x0_n/x0_value/g;s/x0_hi/x0_top/g;s/x0_lo/x0_bottom/g;s/x0_at/x0_start/g;s/x0_after/x0_next/g;s/x0_before/x0_prior/g;s/x0_end/x0_stop/g;s/b4_i/b4_pos/g;s/b4_j/b4_index/g;s/b6_j/b6_index/g;s/b5_end/b5_bound/g;s/T_Division/T_Parts/g;s/f_high/f_upper/g;s/f_low/f_lower/g;s/f_digit/f_byte/g;s/b0_e/b0_limit/g;s/b1_e/b1_limit/g;s/b2_i/b2_index/g;s/b0_chain/b0_left/g;s/b1_chain/b1_right/g'

# Change each conclusion under its actual ID and recompute the archive pin.
mutate 1 '$s/b0_end x0_value/b0_end (x0_value + (1 : Int))/'
mutate 2 '$s/(40 : Int)/(0 : Int)/'
mutate 3 '$s/b0_end x0_value/b0_end (x0_value + (1 : Int))/'
mutate 4 '$s/(40 : Int)/(0 : Int)/'
mutate 5 '$s/x0_high x0_low/x0_low x0_high/g'
mutate 6 '$s/(40 : Int)/(0 : Int)/'
mutate 7 '$s/x0_high x0_low/x0_low x0_high/g'
mutate 8 '$s/(40 : Int)/(0 : Int)/'
mutate 9 '$s/\.f_low/.f_high/'
mutate 10 '$s/(48 : Int)/(47 : Int)/'
mutate 11 '$s/\.f_low/.f_high/'
mutate 12 '$s/x0_limit </x0_limit >/g'
mutate 13 '$s/(10 : Int)/(7 : Int)/'
mutate 14 '$s/b4_end =/b4_end ≠/'
mutate 15 '$s/b6_j < x0_at/b6_j ≥ x0_at/'
mutate 16 '$s/x0_at b7_end/(x0_at + (1 : Int)) b7_end/'
mutate 17 '$s/(10 : Int) ≤/(11 : Int) ≤/'
mutate 18 '$s/x0_limit </x0_limit >/g'
mutate 19 '$s/x2_out = x0_out/x2_out ≠ x0_out/'
mutate 20 '$s/x0_limit </x0_limit >/g'
mutate 21 '$s/x0_n ≥/x0_n </'
mutate 22 '$s/(10 : Int)/(7 : Int)/'
mutate 23 '$s/(48 : Int)/(47 : Int)/'
mutate 24 '$s/x0_at </x0_at >/'
mutate 25 '$s/b4_end =/b4_end ≠/'
mutate 26 '$s/b6_j < x0_at/b6_j ≥ x0_at/'
mutate 27 '$s/x0_at b7_end/(x0_at + (1 : Int)) b7_end/'
mutate 28 '$s/(40 : Int)/(0 : Int)/'
mutate 29 '$s/x0_negative = true/x0_negative = false/g'
mutate 30 '$s/x0_out = x0_out/x0_out ≠ x0_out/'
mutate 31 '$s/(-x0_n)/x0_n/'
mutate 32 '$s/x2_out = x0_out/x2_out ≠ x0_out/'
mutate 33 '$s/x2_out = x0_out/x2_out ≠ x0_out/'
mutate 34 '$s/x0_n ≥/x0_n </'
mutate 35 '$s/(1 : Int)/(0 : Int)/'
mutate 36 '$s/(1 : Int)/(0 : Int)/'
mutate 37 '$s/(40 : Int)/(0 : Int)/'
mutate 38 '$s/x0_negative = true/x0_negative = false/g'
mutate 39 '$s/(35 : Int)/(34 : Int)/'
mutate 40 '$s/(5 : Int)/(4 : Int)/'
mutate 41 '$s/18446744073709551615/18446744073709551614/g'
mutate 42 '$s/-9223372036854775808/-9223372036854775807/g'
mutate 43 '$s/-9223372036854775808/-9223372036854775807/g'
mutate 44 '$s/18446744073709551615/18446744073709551614/g'
mutate 45 '$s/< (0 : Int)/> (0 : Int)/'
mutate 46 '$s/x2_maximum = x0_previous/x2_maximum ≠ x0_previous/'
mutate 47 '$s/x0_past = (none : Option Int)/x0_past = (some (0 : Int))/'
mutate 48 '$s/(51 : Int)/(50 : Int)/'
reject_changes

# Keep the conclusion fixed. Change the branch, carry, field, index,
# return alias, preserved range, or closed literal in one premise.
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '9s/false = true/true = true/'
mutate 2 '10s/cw0_0/x0_out/'
mutate 3 '13s/(1 : Int)/(0 : Int)/'
mutate 4 '21s/cr9/(none : Option Int)/'
mutate 5 '10s/x0_high x0_low/x0_low x0_high/g'
mutate 6 '12s/cr0/(none : Option Int)/'
mutate 7 '28s/t7_2/(1 : Int)/'
mutate 8 '43s/cw20_0/x0_out/'
mutate 9 '6s/(10 : Int)/(9 : Int)/'
mutate 10 '12s/(48 : Int)/(49 : Int)/'
mutate 11 '29s/4294967296/4294967295/'
mutate 12 '10s/true/false/'
mutate 13 '12s/(10 : Int)/(11 : Int)/'
mutate 14 '25s/true/false/'
mutate 15 '32s/t6_0 t7_0/(t6_0 + (1 : Int)) t7_0/'
mutate 16 '13s/(48 : Int)/(47 : Int)/'
mutate 17 '17s/f_high/f_low/'
mutate 18 '28s/(1 : Int)/(2 : Int)/'
mutate 19 '45s/false/true/'
mutate 20 '47s/(none : Option Int)/(some x0_at)/'
mutate 21 '37s/≤ t10_0/≤ x0_limit/'
mutate 22 '40s/t11_0 t12_0/t12_0 t11_0/'
mutate 23 '60s/t16_0 t17_0/t16_0 (0 : Int)/'
mutate 24 '65s/some t18_0/some x0_at/'
mutate 25 '27s/(1 : Int)/(2 : Int)/'
mutate 26 '39s/b6_j < x0_at/b6_j < (0 : Int)/'
mutate 27 '62s/x0_end +/x0_end -/'
mutate 28 '17s/x0_high x0_low/x0_low x0_high/g'
mutate 29 '19s/x0_high x0_low/x0_low x0_high/g'
mutate 30 '14s/true/false/'
mutate 31 '29s/false/true/'
mutate 32 '21s/cw14_0 = x0_out/cw14_0 ≠ x0_out/'
mutate 33 '30s/(-x0_n)/x0_n/'
mutate 34 '16s/(1 : Int)/(0 : Int)/'
mutate 35 '24s/t4_0 b7_end/x0_at b7_end/'
mutate 36 '41s/t8_0 (45/(t8_0 + (1 : Int)) (45/'
mutate 37 '23s/b6_j < t4_0/b6_j < (0 : Int)/'
mutate 38 '43s/(1 : Int)/(2 : Int)/'
mutate 39 '2s/(35 : Int)/(36 : Int)/'
mutate 40 '17s/(4 : Int)/(3 : Int)/g'
mutate 41 '31s/18446744073709551615/18446744073709551614/g'
mutate 42 '44s/-9223372036854775808/-9223372036854775806/g'
mutate 43 '9s/-9223372036854775808/9223372036854775808/g'
mutate 44 '26s/18446744073709551615/18446744073709551614/g'
mutate 45 '40s/= (Makoto.Seq.len x1_maximum)/> (Makoto.Seq.len x1_maximum)/'
mutate 46 '43s/cw15_0/x0_minimum/'
mutate 47 '52s/18446744073709551615/0/g'
mutate 48 '53s/cw18_0/x0_minimum/'
reject_changes

# Keep the formulas fixed and recompute the pin with changed
# declarations, including record layout, divisor and recursion.
change_definition 1 '32s/4294967296/4294967295/'
change_definition 3 '26s/45 : Int/46 : Int/'
change_definition 9 '8s/f_high/f_other/'
change_definition 10 '10s/Int/Bool/'
change_definition 11 '9s/f_low/f_high/'
change_definition 13 '7,14p'
change_definition 14 '16s/< (10 : Int)/< (11 : Int)/'
change_definition 16 '21s/48 : Int/49 : Int/'
change_definition 18 '15,19p'
change_definition 23 '32s/+ x0_low/- x0_low/'
change_definition 29 '26s/sf_decimal/sf_other/'
change_definition 31 '29s/x0_length </x0_length ≤/'
change_definition 35 '21s/sf_decimal/sf_other/'
change_definition 38 '26s/x0_after/x0_before/g'
change_definition 39 '21s/255 : Int/127 : Int/'
change_definition 40 '29s/+ (if/- (if/'
change_definition 43 '31,33p'
change_definition 45 '32s/+ x0_low/- x0_low/'

echo "Wrapper returns, recursive rendering, exact capacity and preserved bytes checked with $coverage."
