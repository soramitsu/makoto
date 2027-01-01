#!/bin/sh
# Selected statements and original declarations from the independent
# iroha_pasta archive 9517f311da775798957ded53513029d45a7b52249028aa75dbc8e983c743c954.
set -eu
derive=$1
coverage=archive-coverage-v273
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-coordinates.XXXXXXXX")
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

write_field() {
    sep=''
    while IFS= read -r part || [ -n "$part" ]; do
        printf '%s%s' "$sep" "$part"
        sep='
'
    done
    printf '\000'
}

pack() {
    write_field < "$work/key$1"
    write_field < "$2"
}

fixture() {
    total=$2
    pin=$3
    labels=$4
    gzip -dc "$here/maintainer/coordinates/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v269 archive-coverage-v271; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 38 .* open 38$' "$work/out"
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
    count=$1
    check 3 "$coverage" "$work/changed" "$(digest "$work/changed")"
    grep -q "^total $count .* open $count$" "$work/out"
    check 1 "$coverage" "$work/changed" "$pin"
}

start_batch() {
    sed "$1" "$work/defs" > "$work/changed"
    if [ -n "$1" ] && cmp -s "$work/defs" "$work/changed"; then exit 1; fi
    printf '\000' >> "$work/changed"
}

changed_equation() {
    start_batch "$1"
    shift
    for item do pack "$item" "$work/$item" >> "$work/changed"; done
    reject_changes "$#"
}

fixture claims 38 7ce71caa1a9cff5328e0f18bd91cdd561b4689c1f9c224161f6427ea51b648dd \
    'coordinate_shape 2 coordinate_build 4 coordinate_zero 6 coordinate_pair 6 coordinate_bytes 4 coordinate_digits 4 coordinate_apply 4 coordinate_preserve 2 coordinate_empty 4 coordinate_entry 2' \
    's/pallas/east/g;s/vesta/west/g;s/pasta_field/records/g;s/T_Fp/T_First/g;s/T_Fq/T_Other/g;s/T_Point/T_Item/g;s/T_Coordinates/T_Pair/g;s/sf_/sf_in_/g;s/x0_/x0_arg_/g'
# Keep all 38 headers, assumptions and identities. Negate the entire
# conclusion of each statement, preserving both typed sets of binders.
tr '\000' '\037' < "$work/claims" | awk '
    BEGIN { RS = "\037" }
    NR == 1 || NR % 2 == 0 { printf "%s\037", $0; next }
    {
        n = split($0, lines, "\n")
        for (i = 1; i < n; i++) printf "%s\n", lines[i]
        sub(/^  /, "", lines[n])
        if (n > 1) printf "  "
        printf "¬(%s)\037", lines[n]
    }
' | tr '\037' '\000' > "$work/changed"
reject_changes 38

# The two refinement rows are followed by 18 pairs of parallel
# wrapper contracts in module order. Check both versions of each.
both() {
    mutate "$1" "$2"
    mutate "$(($1+18))" "$2"
}

# Alter the receiver projections, constructor arguments, tested
# conditions, option results, byte offsets or accumulator aliases.
start_batch ''
mutate 1 '$s/f_z := x0_z/f_z := x0_x/'
mutate 2 '$s/f_z := x0_z/f_z := x0_x/'
both 3 '/h10 :/s/f_z := t2_0/f_z := t1_0/'
both 4 '/h14 :/s/f_z := t3_0/f_z := t1_0/'
both 5 '/h2 :/s/f_z/f_x/'
both 6 '/h14 :/s/sf_spec_identity/sf_spec_bad_point/'
both 7 '/h25 :/s/false/true/'
both 8 '/h23 :/s/true/false/'
both 9 '/h30 :/s/false/true/'
both 10 '/h22 :/s/(128 : Int)/(127 : Int)/'
both 11 '/h34 :/s/(32 : Nat)/(31 : Nat)/'
both 12 '/h12 :/s/f_z := t3_0/f_z := t0_0/'
both 13 '/h79 :/s/f_y := x0_y/f_y := x0_x/'
both 14 '/h163 :/s/f_x := x0_x/f_x := x0_y/'
both 15 '/h10 :/s/ ∧ / ∨ /'
both 16 '/h23 :/s/t3_0/x0_q/'
both 17 '/h93 :/s/false/true/'
both 18 '/h38 :/s/true/false/'
both 19 '/h46 :/s/(0 : Int)/(1 : Int)/'
both 20 '/h51 :/s/(0 : Int)/(1 : Int)/'
reject_changes 38

# A field from the other module has the same layout but a different
# type. Distinguish these even if every spelling in the row is valid.
start_batch ''
mutate 1 '1s/T_Fp/T_Fq/'
mutate 2 '1s/T_Fq/T_Fp/'
mutate 3 '1s/m_pallas\.T_Point/m_vesta.T_Point/'
mutate 21 '1s/m_vesta\.T_Point/m_pallas.T_Point/'
mutate 7 '$s/m_pallas\.T_Coordinates/m_vesta.T_Coordinates/'
mutate 25 '$s/m_vesta\.T_Coordinates/m_pallas.T_Coordinates/'
mutate 15 '1s/T_Fq/T_Fp/g'
mutate 33 '1s/T_Fp/T_Fq/g'
mutate 16 '/h21 :/s/m_pallas/m_vesta/g'
mutate 34 '/h21 :/s/m_vesta/m_pallas/g'
reject_changes 10

# A proof by contradictory branch conditions still requires the
# exact conclusion and the correct return value along that path.
start_batch ''
both 9 '$s/(192 : Int)/(191 : Int)/'
both 10 '$s/(31 : Int)/(30 : Int)/'
both 18 '$s/sf_spec_identity/sf_spec_generator/'
both 19 '$s/(32 : Int)/(16 : Int)/'
both 20 '$s/sf_spec_identity/sf_spec_generator/'
reject_changes 10

# Exercise unique declarations, return types, the whole record
# and each dependency of the checked projections independently.
changed_equation '8s/List Int/Int/' 1 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 33 34 35
changed_equation '29s/List Int/Int/' 2 15 16 17 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38
changed_equation '14s/T_Fp/T_Fq/;65s/T_Fq/T_Fp/' 1 2 3 21 13 31 14 32
changed_equation '13,20H;$G' 1 3 10 13 14 17
changed_equation '22s/T_Fp/T_Fq/;73s/T_Fq/T_Fp/' 7 8 11 25 26 29
changed_equation '83s/4294967295/4294967296/' 3 4 7 8 10 12 13 14 15 16 17 19 20 21 22 25 26 28 30 31 32 33 34 35 37 38
changed_equation '86s/(0 : Int)/(1 : Int)/' 3 4 5 6 7 8 9 10 11 12 15 16 17 19 20 21 22 23 24 25 26 27 28 29 30 33 34 35 37 38
changed_equation '89s/sf_words_digits/sf_words_zero/' 3 4 6 7 8 9 10 12 13 14
changed_equation '92s/f_z/f_y/;167s/f_z/f_y/' 3 4 6 9 13 14 15 16 17 19 20 21 22 24 27 31 32 33 34 35 37 38
changed_equation '98s/f_z/f_x/;164s/f_z/f_x/' 3 4 5 6 7 8 9 11 12 15 16 17 19 20 21 22 23 24 25 26 27 29 30 33 34 35 37 38
changed_equation '104s/(8 : Nat)/(7 : Nat)/;134s/(8 : Nat)/(7 : Nat)/' 3 6 9 15 16 17 18 19 20 21 24 27 33 34 35 36 37 38
changed_equation '107s/4294967293/4294967296/;137s/4294967293/4294967296/' 3 4 6 9 10 15 16 17 18 19 20 21 22 24 27 28 33 34 35 36 37 38
changed_equation '110s/f_x := .*sf_fp_spec_zero, f_y/f_x := MakotoPkg.m_pasta_field.sf_fp_spec_one, f_y/;173s/f_x := .*sf_fq_spec_zero, f_y/f_x := MakotoPkg.m_pasta_field.sf_fq_spec_one, f_y/' 3 6 9 15 16 17 18 19 20 21 24 27 33 34 35 36 37 38
echo 'Verified 38 record and array contracts with both original and renamed declarations. Refused changed types, statements, conditions and definitions.'
