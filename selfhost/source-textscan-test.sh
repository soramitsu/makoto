#!/bin/sh
# Selected statements and original declarations from the independent
# httparse archive 82ddec12373e2898f8c51bf87a9ecb2409ec16929a5bb8b398c31e8094355fe6.
set -eu
derive=$1
coverage=archive-coverage-v245
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-textscan.XXXXXXXX")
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
    gzip -dc "$here/maintainer/textscan/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v241 archive-coverage-v243; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 21 .* open 21$' "$work/out"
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

fixture claims 21 1e2f5543c48fe5eefa90130869d93dd4cd41e6f2bb26a94400d56ea16ae2e8bc \
    'paired_text 2 paired_version 3 decimal_progress 1 decimal_option 4 line_progress 1 line_outcome 4 scan_field_byte 1 scan_field_step 1 scan_field_stop 1 scan_spaces 3' \
    's/httparse/scanner/g;s/http_field/names/g;s/sf_token/sf_identifier/g;s/sf_eq_tail/sf_compare/g;s/sf_version_tail/sf_version/g;s/sf_line_tail/sf_line/g;s/sf_decimal_tail/sf_digit/g;s/sf_space_byte/sf_space/g;s/x0_data/x0_bytes/g;s/x0_left/x0_leftward/g;s/x1_i/x1_cursor/g;s/b3_n/b3_value/g;s/x1_colon/x1_delim/g'

i=1
while [ "$i" -le "$total" ]; do
    mutate "$i" '$s/^  /  ¬(/;$s/$/)/'
    i=$((i+1))
done
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/h29 :/s/(32 : Int)/(31 : Int)/'
mutate 2 '/h20 :/s/false/true/'
mutate 3 '/h26 :/s/(1 : Int)/(2 : Int)/'
mutate 4 '/h23 :/s/true/false/'
mutate 5 '/h11 :/s/false/true/'
mutate 6 '/h6 :/s/true/false/'
mutate 7 '/h37 :/s/(10 : Int)/(11 : Int)/'
mutate 8 '/h26 :/s/true/false/'
mutate 9 '/h36 :/s/true/false/'
mutate 10 '/h17 :/s/false/true/'
mutate 11 '/h36 :/s/(1 : Int)/(2 : Int)/'
mutate 12 '/h37 :/s/= x1_i/= x0_end/'
mutate 13 '/h37 :/s/(-1 : Int)/(-2 : Int)/'
mutate 14 '/h33 :/s/true/false/'
mutate 15 '/h12 :/s/false/true/'
mutate 16 '/h32 :/s/(1 : Int)/(2 : Int)/'
mutate 17 '/h28 :/s/true/false/'
mutate 18 '/h28 :/s/false/true/'
mutate 19 '/h26 :/s/(1 : Int)/(2 : Int)/'
mutate 20 '/h23 :/s/false/true/'
mutate 21 '/h25 :/s/false/true/'
reject_changes
change_definition 1 '76s/(32 : Int)/(33 : Int)/'
change_definition 2 '76s/then True/then False/'
change_definition 3 '124s/(80 : Int)/(81 : Int)/'
change_definition 4 '124s/(49 : Int)/(50 : Int)/'
change_definition 5 '124s/then True/then False/'
change_definition 6 '89s/(-1 : Int)/(-2 : Int)/'
change_definition 7 '84s/(10 : Int)/(11 : Int)/g'
change_definition 8 '84s/(57 : Int)/(58 : Int)/'
change_definition 9 '84s/18446744073709551615/18446744073709551616/'
change_definition 10 '84s/= (0 : Int)/= (1 : Int)/'
change_definition 11 '71s/(9 : Int)/(8 : Int)/'
change_definition 14 '71s/(127 : Int)/(126 : Int)/'
change_definition 15 '71s/(-1 : Int)/(-2 : Int)/'
change_definition 17 '38s/(126 : Int)/(125 : Int)/'
change_definition 18 '92s/(126 : Int)/(127 : Int)/'
change_definition 19 '103s/(1 : Int)/(2 : Int)/g'
change_definition 20 '103s/then True/then False/'
change_definition 21 '108s/(1 : Int)/(2 : Int)/g'
echo 'Verified 21 comparison, number, line and trim claims with renaming. Refused 42 statement edits and 18 changed definitions.'
