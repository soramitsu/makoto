#!/bin/sh
# A subset of the independent Num Bigint export_identity_inventory archive
# 0da7da39b48e0e865f88e8d43d578f91b0b79cdb20b96436ca1d8bceee3cedb9.
# Keep the complete declaration block and original order.
set -eu
derive=$1
coverage=archive-coverage-v203
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-limb-contract.XXXXXXXX")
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
    gzip -dc "$here/maintainer/limb-contract/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v199 archive-coverage-v201; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 84 .* open 84$' "$work/out"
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

fixture claims 84 b7609999bc106b85e5cedf3893a7444b9efa261e543104e83fc0e7fd7a0aabc5 \
    'limb_width 9 limb_sum 9 limb_difference 6 limb_product 7 limb_divide 7 limb_quotient 6 limb_sign 11 limb_write 5 limb_cases 13 limb_literal 11' \
    's/biguint::/unsigned::/g;s/signed_le::/signed::/g;s/m_biguint/m_unsigned/g;s/m_signed_le/m_signed/g;s/T_Ordering/T_Comparison/g;s/v_Less/v_Before/g;s/v_Equal/v_Identical/g;s/v_Greater/v_After/g;s/sf_width/sf_used/g;s/sf_mul/sf_times/g;s/sf_sub/sf_minus/g;s/sf_add/sf_plus/g;s/sf_encoded/sf_written/g;s/x0_magnitude/x0_bytes/g;s/x0_lhs/x0_left/g;s/x0_rhs/x0_right/g;s/x0_n/x0_count/g;s/x0_factor/x0_multiplier/g;s/x0_value/x0_data_value/g;s/b0_j/b0_cursor/g;s/b1_j/b1_pos/g;s/b2_j/b2_prefix/g;s/b3_j/b3_index/g'

# Alter every conclusion, retaining its ID. In incompatible branches
# the mutations test refusal of a different unsupported conclusion.
mutate 1 '$s/(0 : Int)/(256 : Int)/'
mutate 2 '$s/ = / ≠ /'
mutate 3 '$s/ = / ≠ /'
mutate 4 '$s/256/257/'
mutate 5 '$s/¬//'
for i in 6 7 8 9 10 11 12 13 14 15 16 17 18 19; do mutate "$i" '$s/ = / ≠ /'; done
mutate 20 '$s/ = (MakotoPkg/ ≠ (MakotoPkg/'
for i in 21 22 23 24 25; do mutate "$i" '$s/ = / ≠ /'; done
mutate 26 '$s/ = (MakotoPkg/ ≠ (MakotoPkg/'
for i in 27 28 29 30 31 32; do mutate "$i" '$s/ = / ≠ /'; done
mutate 33 '$s/ = (MakotoPkg/ ≠ (MakotoPkg/'
for i in 34 35 36 37 38 39; do mutate "$i" '$s/ = / ≠ /'; done
for i in 40 41 42; do mutate "$i" '$s/↔/↔ ¬/'; done
mutate 43 '$s/ < / > /'
mutate 44 '$s/ ≥ / < /'
mutate 45 '$s/ = / ≠ /'
mutate 46 '$s/ = / ≠ /'
mutate 47 '$s/v_Equal/v_Greater/'
mutate 48 '$s/(1 : Int)/(0 : Int)/'
mutate 49 '$s/(255 : Int)/(254 : Int)/'
mutate 50 '$s/¬//'
mutate 51 '$s/¬//'
mutate 52 '$s/(255 : Int)/(254 : Int)/'
mutate 53 '$s/some (0 : Int)/some (1 : Int)/'
mutate 54 '$s/ = / ≠ /'
mutate 55 '$s/¬//'
mutate 56 '$s/ = / ≠ /'
mutate 57 '$s/→/∧/'
mutate 58 '$s/ = / ≠ /'
mutate 59 '$s/→/∧/'
mutate 60 '$s/ = / ≠ /'
mutate 61 '$s/^  /  ¬ /'
mutate 62 '$s/→/∧/'
mutate 63 '$s/ = / ≠ /'
mutate 64 '$s/ = / ≠ /'
mutate 65 '$s/x3_carry = /x3_carry ≠ /'
for i in 66 67 68 69; do mutate "$i" '$s/ = / ≠ /'; done
mutate 70 '$s/(3 : Int)/(2 : Int)/'
mutate 71 '$s/(51 : Int)/(52 : Int)/'
mutate 72 '$s/(127 : Int)/(126 : Int)/'
mutate 73 '$s/some (1 : Int)/some (0 : Int)/'
mutate 74 '$s/ = / ≠ /'
mutate 75 '$s/¬//'
mutate 76 '$s/v_Equal/v_Less/'
mutate 77 '$s/¬//'
mutate 78 '$s/↔/↔ ¬/'
mutate 79 '$s/≠/=/'
for i in 80 81; do mutate "$i" '$s/some (2 : Int)/some (1 : Int)/'; done
mutate 82 '$s/ = (MakotoPkg/ ≠ (MakotoPkg/'
mutate 83 '$s/¬//'
mutate 84 '$s/(127 : Int)/(126 : Int)/'
reject_changes

# Keep conclusions and identifiers intact and mutate supporting premises.
printf '%s\000' "$(cat "$work/defs")" > "$work/changed"
mutate 1 '2s/(255 : Int)/(300 : Int)/'
mutate 2 '8s/ - (1 : Int)/ - (2 : Int)/'
mutate 3 '7s/x0_b =/x0_b ≠/'
mutate 4 '7s/≥/</'
mutate 5 '3s/≠/=/'
mutate 6 '25s/(1 : Int)/(2 : Int)/'
mutate 7 '22s/false/true/'
mutate 8 '18s/v_Less/v_Equal/'
mutate 9 '20s/v_Greater/v_Less/'
mutate 10 '19s/false/true/'
mutate 11 '54s/false/true/'
mutate 12 '42s/true/false/'
mutate 13 '55s/v_Greater/v_Less/'
mutate 14 '24s/false/true/'
mutate 15 '51s/(256 : Int)/(257 : Int)/'
mutate 16 '59s/(1 : Int)/(2 : Int)/'
mutate 17 '45s/(255 : Int)/(254 : Int)/'
mutate 18 '25s/ = / ≠ /'
mutate 19 '49s/t11_0/(0 : Int)/'
mutate 20 '24s/false/true/'
mutate 21 '54s/ < / > /'
mutate 22 '68s/(1 : Int)/(2 : Int)/'
mutate 23 '48s/(255 : Int)/(254 : Int)/'
mutate 24 '26s/ = / ≠ /'
mutate 25 '52s/t12_0/(0 : Int)/'
mutate 26 '25s/false/true/'
mutate 27 '31s/(256 : Int)/(255 : Int)/'
mutate 28 '64s/(256 : Int)/(255 : Int)/'
mutate 29 '72s/(1 : Int)/(2 : Int)/'
mutate 30 '58s/(255 : Int)/(254 : Int)/'
mutate 31 '39s/ = / ≠ /'
mutate 32 '62s/t22_0/(0 : Int)/'
mutate 33 '38s/false/true/'
mutate 34 '6s/(0 : Int)/(1 : Int)/'
mutate 35 '16s/false/true/'
mutate 36 '6s/(0 : Int)/(1 : Int)/'
mutate 37 '47s/x2_i/(0 : Int)/'
mutate 38 '46s/ = / ≠ /'
mutate 39 '20s/false/true/'
mutate 40 '38s/false/true/'
mutate 41 '39s/ < / > /'
mutate 42 '18s/false/true/'
mutate 43 '7s/ % / + /'
mutate 44 '4s/256/257/'
mutate 45 '7s@ / @ + @'
mutate 46 '10s/ = / ≠ /'
mutate 47 '4s/(255 : Int)/(254 : Int)/'
mutate 48 '2s/(255 : Int)/(254 : Int)/'
mutate 49 '4s/(1 : Int)/(2 : Int)/'
mutate 50 '26s/(1 : Int)/(0 : Int)/g'
mutate 51 '45s/(255 : Int)/(254 : Int)/'
mutate 52 '2s/(255 : Int)/(254 : Int)/'
mutate 53 '12s/(255 : Int)/(254 : Int)/'
mutate 54 '26s/(1 : Int)/(2 : Int)/'
mutate 55 '56s/(0 : Int)/(1 : Int)/'
mutate 56 '10s/true/false/'
mutate 57 '23s/ = / ≠ /'
mutate 58 '20s/128/129/'
mutate 59 '25s/ = / ≠ /'
mutate 60 '22s/128/129/'
mutate 61 '37s/false/true/'
mutate 62 '41s/ = / ≠ /'
mutate 63 '38s/¬//'
mutate 64 '30s/false/true/'
mutate 65 '79s/256/255/'
mutate 66 '97s/(1 : Int)/(2 : Int)/'
mutate 67 '85s/t21_0/(0 : Int)/'
mutate 68 '75s/256/255/'
mutate 69 '47s/false/true/'
mutate 70 '2s/(128 : Int)/(127 : Int)/'
mutate 71 '41s/(5 : Nat)/(7 : Nat)/'
mutate 72 '4s/(128 : Int)/(127 : Int)/'
mutate 73 '6s/(0 : Nat)/(1 : Nat)/;6s/(0 : Int)/(1 : Int)/'
total=73
reject_changes

# Check the separate declaration binding as well as the recurrence.
change_definition 6 '13s/≠/=/'
change_definition 12 '18s/ < / > /'
change_definition 8 '23s/v_Less/v_Greater/'
change_definition 17 '26s/x0_i < /x0_i > /'
change_definition 40 '29s/(255 : Int)/(254 : Int)/g'
change_definition 48 '34s/≤/</'
change_definition 15 '37s/(256 : Int)/(257 : Int)/'
change_definition 17 '42s/(256 : Int)/(255 : Int)/'
change_definition 21 '45s/ < / > /g'
change_definition 23 '50s/(256 : Int)/(255 : Int)/'
change_definition 27 '53s/(256 : Int)/(257 : Int)/'
change_definition 30 '58s/(256 : Int)/(255 : Int)/'
change_definition 43 '61s/ % / + /'
change_definition 2 '64s/(256 : Int)/(255 : Int)/'
change_definition 3 '69s/(256 : Int)/(255 : Int)/'
change_definition 5 '72s/then True/then False/'
change_definition 56 '77s/(128 : Int)/(129 : Int)/g'
change_definition 1 '80s/else (0 : Int)/else (256 : Int)/'
change_definition 65 '83s/(256 : Int)/(257 : Int)/'
change_definition 68 '88s/(255 : Int)/(254 : Int)/'
change_definition 47 '8s/v_Greater/v_Less/'
change_definition 6 '12,15p'
change_definition 15 '36,37s/x0_rhs/x0_lhs/g'
change_definition 72 '88s/sf_sign_carry/sf_other/'

echo "Limb arithmetic, division, signed encoding and refusal cases checked with $coverage."
