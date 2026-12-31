#!/bin/sh
# Selected statements and original declarations from the independent
# percent_encoding archive 69b6b554cb70fd2cb5b27e59d08f2bbcf364237d3f09327f1d722a8d00ca264a.
set -eu
derive=$1
coverage=archive-coverage-v225
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-classify.XXXXXXXX")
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
    gzip -dc "$here/maintainer/classify/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v221 archive-coverage-v223; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 13 .* open 13$' "$work/out"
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

fixture claims 13 ef227acb7b4640d17addbd0a04af62354739f28cd15a45df0ed5e00f1a74469b \
    'classify_constants 3 classify_change 2 classify_step 6 classify_combine 2' \
    's/percent_encoding/component/g;s/sf_escapes/sf_member/g;s/T_AsciiSet/T_Table/g;s/x1_i/x1_index/g;s/x1_members/x1_table/g;s/b0_b/b0_index/g;s/b1_b/b1_byte/g;s/b2_b/b2_byte/g'

i=1
while [ "$i" -le "$total" ]; do
    mutate "$i" '$s/^  /  ¬(/;$s/$/)/'
    i=$((i+1))
done
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/h1 :/s/(0 : Int)/(1 : Int)/'
mutate 2 '/h12 :/s/127/126/'
mutate 3 '/h23 :/s/90/91/'
mutate 4 '/h53 :/s/(1 : Int)/(2 : Int)/'
mutate 5 '/h11 :/s/false/true/'
mutate 6 '/h11 :/s/(1 : Int)/(0 : Int)/'
mutate 7 '/h11 :/s/(0 : Int)/(1 : Int)/'
mutate 8 '/h25 :/s/x0_right/x0_left/'
mutate 9 '/h43 :/s/x3_members/x2_members/'
mutate 10 '/h10 :/s/∨/∧/'
mutate 11 '/h18 :/s/ = (0 : Int)/ ≠ (0 : Int)/'
mutate 12 '/h28 :/s/t5_0/t6_0/'
mutate 13 '/h13 :/s/x1_members/x0_members/'
reject_changes
change_definition 1 '14s/128/127/'
change_definition 2 '14s/∨/∧/'
change_definition 5 '14s/≠/=/'
change_definition 6 '14s/≥/>/'
change_definition 7 '14s/≤/</'
change_definition 8 '8s/List Int/List Bool/'
change_definition 9 '8s/f_members/f_values/'
change_definition 10 '14s/128/129/'
change_definition 11 '8s/List Int/List Bool/'
change_definition 12 '8s/f_members/f_values/'
change_definition 13 '14s/≠/=/'
echo 'Verified 13 ASCII membership claims with renaming. Refused 26 changed statements and 11 changed declarations.'
