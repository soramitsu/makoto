#!/bin/sh
# Selected statements and original declarations from the independent
# percent_encoding archive 69b6b554cb70fd2cb5b27e59d08f2bbcf364237d3f09327f1d722a8d00ca264a.
set -eu
derive=$1
coverage=archive-coverage-v215
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-percent.XXXXXXXX")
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
    gzip -dc "$here/maintainer/percent/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v211 archive-coverage-v213; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 76 .* open 76$' "$work/out"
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

fixture claims 76 875bb4a130c1da4a14522c5b4e6063961c504743e1c21f6cb51689795d58a153 \
    'escape_size 25 escape_index 21 success_result 23 success_size 7' \
    's/percent_encoding/codec/g;s/sf_escape_value/sf_unit/g;s/sf_digit_value/sf_digit/g;s/sf_source/sf_pos/g;s/sf_decoded_size/sf_count/g;s/x0_input/x0_raw/g;s/x1_text/x1_bytes/g;s/b0_n/b0_size/g'

# Change the claimed result of every application.
i=1
while [ "$i" -le "$total" ]; do
    mutate "$i" '$s/([0-9][0-9]* : Int)$/(9999 : Int)/'
    i=$((i+1))
done
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"

# Preserve the target and change the selected arm, a premise, the
# byte list, or the alias connecting a caller to the callee.
total=18
mutate 1 's/h72 : x1_text = cw40_0/h72 : x1_text = x1_text/'
mutate 2 's/h73 : t6_0 = cr40/h73 : t6_0 = t6_0/'
mutate 3 's/h74 : x0_written = t6_0/h74 : x0_written = x0_written/'
mutate 4 's/h76 : x0_written = (some (17 : Int))/h76 : x0_written = none/'
mutate 5 '/h71 : match/s/sf_encodes cw40_0/sf_encodes x0_input/'
mutate 6 '/h31 : x0_input =/s/65 : Int/256 : Int/'
mutate 7 '/h31 : x0_input =/s/(65 : Int), //'
mutate 8 '/h84 : x1_text =/s/65 : Int/256 : Int/'
mutate 15 's/h84 : x1_text =/h84 : x0_input =/'
mutate 21 's/h165 : x0_n = (some (7 : Int))/h165 : x0_n = (some (8 : Int))/'
mutate 22 's/h162 : t13_0 = cr99/h162 : t13_0 = t13_0/'
mutate 23 '/h160 : match/s/sf_decodes cw99_0 x1_text b0_n/sf_decodes cw99_0 x1_text (0 : Int)/'
mutate 28 '/h1 : x0_input =/s/37 : Int/256 : Int/'
mutate 44 's/h1 : x0_input =/h1 : x0_expected =/'
mutate 59 '/h106 : match/s/sf_decodes cw67_0/sf_decodes x0_input/'
mutate 60 's/h111 : x0_n = (some (16 : Int))/h111 : x0_n = none/'
mutate 75 '/h3 : x0_escaped_text =/s/37 : Int/256 : Int/'
mutate 76 '/h3 : x0_escaped_text =/s/55 : Int/90 : Int/'
reject_changes

# A procedure must also recognize the equations and recursive guards.
change_definition 8 '36s/(48 : Int)/(49 : Int)/'
change_definition 8 '39s/(37 : Int)/(38 : Int)/'
change_definition 8 '50s/(3 : Int)/(2 : Int)/'
change_definition 8 '51s/+/-/'
change_definition 15 '36s/(97 : Int)/(98 : Int)/'
change_definition 15 '39s/(37 : Int)/(38 : Int)/'
change_definition 15 '42s/(3 : Int)/(2 : Int)/'
change_definition 15 '45s/(255 : Int)/(254 : Int)/'
change_definition 15 '46s/+/-/'
echo 'Replayed 76 percent codec claims and their renamings. Refused 76 changed goals, 18 changed premises and nine changed definitions.'
