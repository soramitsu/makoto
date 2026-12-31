#!/bin/sh
# A subset of the independent Bech32 export_identity_inventory archive
# 33bdd929d4469cddb519466119d2dc9062771cea8d9ef8c2da8e99c7a54a386b.
# Keep the complete declaration block and original order.
set -eu
derive=$1
coverage=archive-coverage-v201
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-radix-contract.XXXXXXXX")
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
    gzip -dc "$here/maintainer/radix-contract/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v197 archive-coverage-v199; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 65 .* open 65$' "$work/out"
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

fixture claims 65 e230cad32db95ec942162bdf7d8c23347fa9a6d65af2617269edf523434d92b6 \
    'radix_extent 8 radix_print 6 radix_state 6 radix_consume 2 radix_digit 9 radix_encode 10 radix_match 8 radix_verify 3 radix_decode 5 radix_literal 8' \
    's/bech32_checksum::/probe::/g;s/m_bech32_checksum/m_probe/g;s/T_Variant/T_Scheme/g;s/v_Bech32/v_Code/g;s/sf_absorb/sf_accumulate/g;s/sf_check/sf_validate/g;s/sf_folded/sf_lower/g;s/sf_printable/sf_ascii/g;s/sf_symbol_index/sf_lookup/g;s/sf_polymod/sf_step/g;s/x0_hrp/x0_label/g;s/x0_text/x0_input_text/g;s/x0_output/x0_result/g;s/x0_size/x0_count/g;s/x0_at/x0_offset/g;s/x0_left/x0_rest/g;s/b0_j/b0_pos/g;s/b0_tail/b0_trailer/g;s/b1_j/b1_digit/g;s/b2_j/b2_index/g'

# Alter every conclusion, retaining its ID. In incompatible branches
# the mutations test refusal of a different unsupported conclusion.
# Each transformation changes the asserted bound, result, or relation.
for i in 1 2 3 4; do mutate "$i" '$s/(0 : Int)/(4294967296 : Int)/'; done
for i in 5 6; do mutate "$i" '$s/= (6 : Int)/= (5 : Int)/'; done
for i in 7 8; do mutate "$i" '$s/(255 : Int)/(0 : Int)/'; done
mutate 9 '$s/↔/↔ ¬/'
for i in 10 11; do mutate "$i" '$s/→/∧/'; done
mutate 12 '$s/≠/=/'
for i in 13 14; do mutate "$i" '$s/ = (some/ ≠ (some/'; done
mutate 15 '$s/< (32 : Int)/< (0 : Int)/'
mutate 16 '$s/≠/=/'
mutate 17 '$s/ = (some/ ≠ (some/'
mutate 18 '$s/< (32 : Int)/< (0 : Int)/'
mutate 19 '$s/≠/=/'
for i in 20 21 22 23; do mutate "$i" '$s/(18446744073709551615 : Int)/(0 : Int)/'; done
mutate 24 '$s/ < / > /'
mutate 25 '$s/ ≤ / > /'
mutate 26 '$s/≠/=/'
mutate 27 '$s/(49 : Int)/(50 : Int)/'
mutate 28 '$s/(1023 : Int)/(0 : Int)/'
for i in 29 30 31 32; do mutate "$i" '$s/≠/=/'; done
mutate 33 '$s/some (0 : Int)/some (1 : Int)/'
mutate 34 '$s/ = / ≠ /'
for i in 35 36 37 38 39; do mutate "$i" '$s/↔/↔ ¬/'; done
for i in 40 41 42 43; do mutate "$i" '$s/ = / ≠ /'; done
mutate 44 '$s/< (32 : Int)/< (0 : Int)/'
for i in 45 46; do mutate "$i" '$s/ = / ≠ /'; done
mutate 47 '$s/(10 : Int)/(11 : Int)/'
mutate 48 '$s/≠/=/'
for i in 49 50 51; do mutate "$i" '$s/ = / ≠ /'; done
mutate 52 '$s/< (32 : Int)/< (0 : Int)/'
mutate 53 '$s/= (32 : Int)/= (31 : Int)/'
for i in 54 55 56 57 58 59; do mutate "$i" '$s/↔/↔ ¬/'; done
mutate 60 '$s/(8 : Int)/(7 : Int)/'
mutate 61 '$s/(19 : Int)/(18 : Int)/'
mutate 62 '$s/≠/=/'
mutate 63 '$s/(6 : Nat)/(7 : Nat)/'
mutate 64 '$s/≠/=/'
mutate 65 '$s/≠/=/'
reject_changes

# Keep conclusions and identifiers intact and mutate supporting premises.
printf '%s\000' "$(cat "$work/defs")" > "$work/changed"
mutate 9 '7s/¬//'
mutate 10 '51s/true/false/'
mutate 11 '55s/true/false/'
mutate 12 '67s/some t24_0/none : Option (List Int)/'
mutate 16 '73s/some t27_0/none : Option (List Int)/'
mutate 19 '13s/false/true/'
mutate 24 '33s/false/true/'
mutate 27 '36s/(49 : Int)/(50 : Int)/'
mutate 29 '55s/true/false/'
mutate 30 '115s/true/false/'
mutate 31 '115s/false/true/'
mutate 32 '120s/ = / ≠ /'
mutate 34 '66s/(705979059 : Int)/(705979058 : Int)/'
mutate 35 '5s/false/true/'
mutate 36 '64s/(1 : Int)/(2 : Int)/'
mutate 37 '26s/true/false/'
mutate 39 '13s/false/true/'
mutate 40 '32s/(1 : Int)/(2 : Int)/'
mutate 41 '42s/(1 : Int)/(2 : Int)/'
mutate 42 '20s/(1 : Int)/(2 : Int)/'
mutate 45 '80s/(1 : Int)/(2 : Int)/'
mutate 46 '41s/x1_state/(0 : Int)/'
mutate 47 '2s/(65 : Int)/(66 : Int)/'
mutate 48 '2s/(66 : Int)/(98 : Int)/'
mutate 49 '15s/ = x0_h/ = (0 : Int)/'
mutate 50 '16s/ + / - /'
mutate 51 '23s/false/true/'
mutate 52 '23s/true/false/'
mutate 53 '14s/false/true/'
mutate 54 '33s/(1 : Int)/(2 : Int)/'
mutate 55 '30s/true/false/'
mutate 56 '12s/false/true/'
mutate 57 '47s/(1 : Int)/(2 : Int)/'
mutate 58 '28s/false/true/'
mutate 59 '20s/ = x0_expected/ ≠ x0_expected/'
mutate 60 '19s/(108 : Int)/(109 : Int)/'
mutate 61 '22s/(76 : Int)/(77 : Int)/'
total=37
reject_changes

# A different equation, constructor, reference or binder must
# not authorize the original proof. Use the new digest each time.
change_definition 47 '13s/(32 : Int)/(31 : Int)/'
change_definition 9 '16s/(126 : Int)/(125 : Int)/'
change_definition 9 '15,18p'
change_definition 10 '21s/(83 : Int)/(84 : Int)/'
change_definition 34 '24s/(996825010 : Int)/(996825011 : Int)/'
change_definition 40 '27s/(32 : Int)/(31 : Int)/'
change_definition 41 '32s/(31 : Int)/(30 : Int)/'
change_definition 42 '37s/(0 : Int)/(1 : Int)/g'
change_definition 30 '42s/(734539939 : Int)/(734539940 : Int)/'
change_definition 43 '45s/(31 : Int)/(30 : Int)/'
change_definition 45 '48s/(15 : Int)/(14 : Int)/'
change_definition 14 '53s/= (0 : Int)/= (1 : Int)/'
change_definition 60 '56s/(113 : Int)/(114 : Int)/'
change_definition 54 '59s/then True/then False/'
change_definition 52 '64s/(113 : Int)/(114 : Int)/'
change_definition 57 '69s/≠ (32 : Int)/≠ (31 : Int)/'
change_definition 29 '74s/(49 : Int)/(50 : Int)/'
change_definition 61 '8s/v_Bech32m/v_Bech32/'
change_definition 10 '20,21s/x0_size/x0_h/g'
change_definition 9 '16s/b0_/x0_/g'

echo "Radix contracts, encoded symbols and rejection cases checked with $coverage."
