#!/bin/sh
# Selected statements and original declarations from the independent
# percent_encoding archive 69b6b554cb70fd2cb5b27e59d08f2bbcf364237d3f09327f1d722a8d00ca264a.
set -eu
derive=$1
coverage=archive-coverage-v231
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-mask.XXXXXXXX")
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
    gzip -dc "$here/maintainer/mask/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v227 archive-coverage-v229; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 20 .* open 20$' "$work/out"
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

fixture claims 20 e220092b6b5fb4bfa113380af4708bdfcd3454a6638b0516df2c87beab8df96a \
    'mask_predicate 8 mask_prefix 11 mask_flag 1' \
    's/percent_encoding/component/g;s/sf_escapes/sf_contains/g;s/sf_encoded_size/sf_measure/g;s/T_AsciiSet/T_Mask/g;s/x0_input/x0_data/g;s/x0_set/x0_filter/g;s/b0_b/b0_value/g;s/x0_high/x0_top/g'

i=1
while [ "$i" -le "$total" ]; do
    mutate "$i" '$s/^  /  ¬(/;$s/$/)/'
    i=$((i+1))
done
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/h2 :/s/(32 : Int)/(66 : Int)/'
mutate 2 '/h12 :/s/(32 : Int)/(33 : Int)/'
mutate 3 '/h17 :/s/(37 : Int)/(38 : Int)/'
mutate 4 '/h22 :/s/∨/∧/'
mutate 5 '/h22 :/s/↔/→/'
mutate 6 '/h31 :/s/(65 : Int)/(32 : Int)/'
mutate 7 '/h12 :/s/x0_initial/x0_with_space/'
mutate 8 '/h17 :/s/(37 : Int)/(39 : Int)/'
mutate 9 '/h31 :/s/(47 : Int)/(37 : Int)/'
mutate 10 '/h31 :/s/(232 : Int)/(65 : Int)/'
mutate 11 '/h31 :/s/(170 : Int)/(66 : Int)/'
mutate 12 '/h31 :/s/(160 : Int)/(67 : Int)/'
mutate 13 '/h27 :/s/≠/=/'
mutate 14 '/h29 :/s/t5_0/t0_0/'
mutate 15 '/h92 :/s/¬//'
mutate 16 '/h102 :/s/255 : Int/0 : Int/'
mutate 17 '/h6 :/s/90 : Int/89 : Int/'
mutate 18 '/h6 :/s/256 : Int/128 : Int/'
mutate 19 '/h1 :/s/126 : Int/90 : Int/'
mutate 20 '/h8 :/s/t0_0/x0_strict/'
reject_changes
change_definition 1 '14s/128 : Int/127 : Int/'
change_definition 4 '8s/f_members/f_other/'
change_definition 7 '20s/(1 : Int)/(2 : Int)/'
change_definition 8 '17s/(3 : Int)/(2 : Int)/'
change_definition 12 '14s/≠/=/'
change_definition 13 '8s/List Int/List Bool/'
change_definition 16 '14s/∨/∧/'
change_definition 20 '17s/(1 : Int)/(2 : Int)/'
echo 'Verified 20 finite table and length claims with renaming. Refused 40 changed statements and eight changed declarations.'
