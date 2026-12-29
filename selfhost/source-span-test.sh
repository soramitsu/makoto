#!/bin/sh
# Selected statements and original declarations from the independent
# percent_encoding archive 69b6b554cb70fd2cb5b27e59d08f2bbcf364237d3f09327f1d722a8d00ca264a.
set -eu
derive=$1
coverage=archive-coverage-v221
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-span.XXXXXXXX")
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
    gzip -dc "$here/maintainer/span/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v217 archive-coverage-v219; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 10 .* open 10$' "$work/out"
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

fixture claims 10 922b1d397eeadd2859a95776d47e172eab7be2642e7b5e1e46e8974e259d8c55 \
    'span_growth 1 span_width 2 span_limits 2 span_source 1 span_positive 1 span_suffix 3' \
    's/percent_encoding/url/g;s/sf_width/sf_stride/g;s/sf_source/sf_offset/g;s/T_AsciiSet/T_Table/g;s/x0_n/x0_count/g;s/x0_b/x0_value/g;s/x0_input/x0_data/g;s/x0_set/x0_table/g'

# Keep the original domains, then vary the increment, hypothesis,
# inequality or successor in the conclusion of each statement.
mutate 1 '$s/(1 : Int)/(2 : Int)/'
mutate 2 '$s/(3 : Int)/(1 : Int)/'
mutate 3 '$s/(1 : Int)/(3 : Int)/'
mutate 4 '$s/(1 : Int)/(2 : Int)/'
mutate 5 '$s/≤/≥/'
mutate 6 '$s/(3 : Int)/(2 : Int)/'
mutate 7 '$s/(0 : Int)/(1 : Int)/'
mutate 8 '$s/(3 : Int)/(2 : Int)/g'
mutate 9 '$s/(1 : Int)/(2 : Int)/g'
mutate 10 '$s/(1 : Int)/(2 : Int)/'
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 's/h3 : ((0 : Int)/h3 : ((1 : Int)/'
mutate 2 's/128 : Int/127 : Int/g'
mutate 3 's/255 : Int/256 : Int/'
mutate 4 's/h2 : (0 : Int)/h2 : (1 : Int)/'
mutate 5 's/x0_a ≤ x0_b/x0_b ≤ x0_a/'
mutate 6 's/x0_b ≤ (Makoto.Seq.len/x0_b ≥ (Makoto.Seq.len/'
mutate 7 's/(0 : Int) ≤ x0_r/(1 : Int) ≤ x0_r/'
mutate 8 's/x0_s < (Makoto.Seq.len/x0_s ≤ (Makoto.Seq.len/'
mutate 9 's/255 : Int/256 : Int/'
mutate 10 's/x0_s < (Makoto.Seq.len/x0_s > (Makoto.Seq.len/'
reject_changes
change_definition 1 '20s/(255 : Int)/(254 : Int)/'
change_definition 2 '14s/128 : Int/127 : Int/'
change_definition 3 '17s/(1 : Int)/(2 : Int)/'
change_definition 4 '42s/(3 : Int)/(2 : Int)/'
change_definition 4 '45s/(1 : Int)/(2 : Int)/'
change_definition 5 '17s/(1 : Int)/(0 : Int)/'
change_definition 6 '20s/(1 : Int)/(2 : Int)/'
change_definition 7 '50s/(3 : Int)/(2 : Int)/'
change_definition 8 '39s/37 : Int/38 : Int/'
change_definition 9 '36s/48 : Int/49 : Int/'
change_definition 10 '51s/+/-/'
echo 'Verified ten codec lemmas and their renamings. Refused 20 changed claims and 11 changed equations.'
