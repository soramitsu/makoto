#!/bin/sh
# Selected statements and original declarations from the independent
# iroha_pasta archive 9517f311da775798957ded53513029d45a7b52249028aa75dbc8e983c743c954.
set -eu
derive=$1
coverage=archive-coverage-v271
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-wrapper.XXXXXXXX")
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
    gzip -dc "$here/maintainer/wrapper/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v267 archive-coverage-v269; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 41 .* open 41$' "$work/out"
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

fixture claims 41 fec3e6b04733e8924071ecef1068e7a543ceae5b5d286c9e11013666d80deec2 \
    'wrap_vector 2 wrap_result 18 wrap_implication 2 wrap_test 3 wrap_unreachable 4 wrap_some 4 wrap_choice 4 wrap_guard 2 wrap_origin 2' \
    's/pasta_field/lists/g;s/T_Fp/T_First/g;s/T_Fq/T_Second/g;s/sf_words_zero/sf_empty/g;s/sf_words_digits/sf_small/g;s/x0_a/x0_value_in/g;s/x0_w/x0_items/g;s/x0_limbs/x0_cells/g;s/cr3/cr53/g'

# The postconditions are parametric in the other call arguments.
tr '\000' '\037' < "$work/claims" | sed 's/2356735155/2356735156/g' | tr '\037' '\000' > "$work/alternate"
if cmp -s "$work/claims" "$work/alternate"; then exit 1; fi
positive "$work/alternate"
i=1
while [ "$i" -le 41 ]; do
    mutate "$i" '$s/^  /  ¬(/;$s/$/)/'
    i=$((i+1))
done
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/h1 :/s/(8 : Int)/(7 : Int)/g'
mutate 2 '/h1 :/s/(8 : Int)/(9 : Int)/g'
# Both distinct record types exercise the same nine routes.
for first in 3 21; do
    mutate "$first" '/h7 :/s/sf_words_digits/sf_words_zero/'
    mutate "$((first+1))" '/h8 :/s/false/true/'
    mutate "$((first+2))" '/h7 :/s/false/true/'
    mutate "$((first+3))" '/h9 :/s/sf_words_digits/sf_words_zero/'
    mutate "$((first+4))" '/h27 :/s/sf_words_digits/sf_words_zero/'
    mutate "$((first+5))" '/h10 :/s/sf_words_digits/sf_words_zero/'
    mutate "$((first+6))" '/h10 :/s/sf_words_digits/sf_words_zero/'
    mutate "$((first+7))" '/h7 :/s/sf_words_digits/sf_words_zero/'
    mutate "$((first+8))" '/h8 :/s/sf_words_zero cr2/sf_words_digits cr2/'
    mutate "$((first+9))" '/h10 :/s/sf_words_digits/sf_words_zero/'
    mutate "$((first+10))" '/h9 :/s/sf_words_digits/sf_words_zero/'
    mutate "$((first+11))" '/h4 :/s/(0 : Int)/(1 : Int)/'
    mutate "$((first+12))" '/h6 :/s/false/true/'
    mutate "$((first+13))" '/h12 :/s/sf_words_digits/sf_words_zero/'
    mutate "$((first+14))" '/h24 :/s/true/false/'
    mutate "$((first+15))" '/h25 :/s/false/true/'
    mutate "$((first+16))" '/h13 :/s/true/false/'
    mutate "$((first+17))" '/h14 :/s/true/false/'
done
mutate 39 '/h2 :/s/(0 : Int)/(1 : Int)/'
mutate 40 '/h10 :/s/sf_words_digits/sf_words_zero/'
mutate 41 '/h7 :/s/(0 : Int)/(1 : Int)/'
reject_changes
change_definition 1 '8s/List Int/Int/'
change_definition 2 '29s/List Int/Int/'
change_definition 3 '89s/sf_words_digits/sf_words_zero/'
change_definition 21 '125s/sf_words_digits/sf_words_zero/'
change_definition 11 '95s/sf_words_zero/sf_words_digits/'
change_definition 29 '128s/sf_words_zero/sf_words_digits/'
change_definition 14 '86s/(0 : Int)/(1 : Int)/'
change_definition 39 '86s/(7 : Int)/(6 : Int)/'
change_definition 40 '83s/4294967295/4294967294/'
change_definition 3 '88,89p'
change_definition 11 '7,11p'
echo 'Verified 41 record and list contracts with renaming and alternative inputs. Refused 82 statement edits and 11 altered declarations.'
