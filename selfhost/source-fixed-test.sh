#!/bin/sh
# Selected statements and original declarations from the independent
# iroha_pasta archive 9517f311da775798957ded53513029d45a7b52249028aa75dbc8e983c743c954.
set -eu
derive=$1
coverage=archive-coverage-v277
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-fixed.XXXXXXXX")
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
    gzip -dc "$here/maintainer/fixed/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v273 archive-coverage-v275; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 68 .* open 68$' "$work/out"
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

fixture claims 68 d9c245095052a4a47a22549a0c142398af3484a49ceac3f89d6b07780842ef4a \
    'fixed_some 2 fixed_projection 2 fixed_step 2 fixed_initial 2 fixed_toggle 2 fixed_payload 2 fixed_fields 12 fixed_byte 2 fixed_option 8 fixed_triple_input 12 fixed_triple_option 8 fixed_pair_input 4 fixed_pair_option 4 fixed_buffer_input 3 fixed_buffer_option 3' \
    's/pasta_field/cells/g;s/pallas/left/g;s/vesta/right/g;s/T_Fp/T_First/g;s/T_Fq/T_Second/g;s/sf_/sf_helper_/g;s/x0_s/x0_x/g;s/x0_p/x0_object/g;s/x0_w/x0_array/g;s/x0_a/x0_word/g;s/x2_round/x2_step/g'

# A nonzero record may change its first cell while retaining its
# length, element bounds and status. Byte contents in the optional
# output can also vary without changing the constructor.
tr '\000' '\037' < "$work/claims" | sed 's/(4294967293 : Int)/(4294967292 : Int)/g;s/(33 : Int), (116 : Int)/(34 : Int), (116 : Int)/g' | tr '\037' '\000' > "$work/alternate"
if cmp -s "$work/claims" "$work/alternate"; then exit 1; fi
positive "$work/alternate"

i=1
while [ "$i" -le 68 ]; do
    if [ "$i" -le 12 ]; then mutate "$i" '$s/^  /  ¬(/;$s/$/)/'
    else mutate "$i" 's/^/¬(/;s/$/)/'
    fi
    i=$((i+1))
done
reject_changes

# Change the taken branch, an assignment or the actual output
# refinement. Check the same method on both record instantiations.
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/h1 :/s/(8 : Int)/(7 : Int)/g'
mutate 2 '/h1 :/s/(8 : Int)/(9 : Int)/g'
mutate 3 '/h28 :/s/(some t14_0)/(none : Option (List Int))/'
mutate 4 '/h28 :/s/(some t13_0)/(none : Option (List Int))/'
for first in 5 9; do
    mutate "$first" '/h111 :/s/(1 : Int)/(2 : Int)/'
    mutate "$((first+1))" '/h18 :/s/false/true/'
    mutate "$((first+2))" '/h28 :/s/f_pending := true/f_pending := false/'
    mutate "$((first+3))" '/h32 :/s/f_pending := false/f_pending := true/'
done
for first in 13 55; do
    mutate "$first" 's/(8 : Int)/(7 : Int)/g'
    mutate "$((first+1))" 's/spec_zero/spec_one/g'
    mutate "$((first+2))" 's/(8 : Int)/(7 : Int)/g'
    mutate "$((first+3))" 's/spec_generator/spec_identity/g'
    mutate "$((first+4))" 's/(8 : Int)/(7 : Int)/g'
    mutate "$((first+5))" 's/spec_identity/spec_generator/g'
    mutate "$((first+6))" 's/(8 : Int)/(7 : Int)/g'
    mutate "$((first+7))" 's/(8 : Int)/(7 : Int)/g'
    mutate "$((first+8))" 's/(255 : Int)/(0 : Int)/g'
    mutate "$((first+9))" 's/(8 : Int)/(7 : Int)/g'
    mutate "$((first+10))" 's/(255 : Int)/(0 : Int)/g'
    mutate "$((first+11))" 's/(8 : Int)/(7 : Int)/g'
    mutate "$((first+12))" 's/(8 : Int)/(7 : Int)/g'
    mutate "$((first+13))" 's/(32 : Int)/(0 : Int)/g'
done
for first in 27 38; do
    mutate "$first" 's/(8 : Int)/(7 : Int)/g'
    mutate "$((first+1))" 's/(8 : Int)/(7 : Int)/g'
    mutate "$((first+2))" 's/(255 : Int)/(0 : Int)/g'
    mutate "$((first+3))" 's/(8 : Int)/(7 : Int)/g'
    mutate "$((first+4))" 's/spec_minus_one/spec_zero/g'
    mutate "$((first+5))" 's/(8 : Int)/(7 : Int)/g'
    mutate "$((first+6))" 's/spec_zero/spec_one/g'
    mutate "$((first+7))" 's/(8 : Int)/(7 : Int)/g'
    mutate "$((first+8))" 's/spec_one/spec_zero/g;s/false = true/true = true/g'
    mutate "$((first+9))" 's/(8 : Int)/(7 : Int)/g'
    mutate "$((first+10))" 's/spec_zero/spec_one/g'
done
mutate 49 's/(32 : Nat)/(31 : Nat)/g'
mutate 50 's/(31 : Nat)/(32 : Nat)/g'
mutate 51 's/(33 : Int), (116 : Int)/(256 : Int), (116 : Int)/g'
mutate 52 's/(0 : Nat)/(31 : Nat)/g'
mutate 53 's/(32 : Nat)/(33 : Nat)/g'
mutate 54 's/(33 : Nat)/(32 : Nat)/g'
reject_changes
change_definition 1 '43s/State/Sponge/'
change_definition 2 '58s/State/Sponge/'
change_definition 5 '146s/f_x2/f_x1/'
change_definition 6 '149s/true/false/'
change_definition 7 '44s/Bool/Int/'
change_definition 8 '146s/f_x1/f_x0/'
change_definition 9 '155s/f_x2/f_x1/'
change_definition 10 '158s/true/false/'
change_definition 11 '59s/Bool/Int/'
change_definition 12 '155s/f_x1/f_x0/'
change_definition 13 '8s/List Int/Int/'
change_definition 14 '104s/(0 : Int)/(1 : Int)/'
change_definition 15 '22s/T_Fp/T_Fq/'
change_definition 16 '98s/f_z/f_y/'
change_definition 18 '110s/fp_spec_zero/fp_spec_one/g'
change_definition 24 '109,110p'
change_definition 31 '95s/sf_words_zero/sf_words_digits/'
change_definition 33 '86s/(0 : Int)/(1 : Int)/g'
change_definition 34 '107s/4294967293/18446744073709551616/'
change_definition 37 '104s/(8 : Nat)/(7 : Nat)/'
change_definition 38 '29s/List Int/Int/'
change_definition 42 '128s/sf_words_zero/sf_words_digits/'
change_definition 47 '134s/(8 : Nat)/(9 : Nat)/'
change_definition 56 '134s/(0 : Int)/(1 : Int)/'
change_definition 57 '73s/T_Fq/T_Fp/'
change_definition 58 '164s/f_z/f_y/'
change_definition 60 '173s/fq_spec_zero/fq_spec_one/g'
change_definition 68 '172,173p'
echo 'Verified 68 nested record and buffer claims. Refused 136 statement edits and 28 declaration changes.'
