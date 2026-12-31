#!/bin/sh
# Selected statements and original declarations from the independent
# httparse archive 82ddec12373e2898f8c51bf87a9ecb2409ec16929a5bb8b398c31e8094355fe6.
set -eu
derive=$1
coverage=archive-coverage-v237
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-delimiter.XXXXXXXX")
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
    gzip -dc "$here/maintainer/delimiter/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v233 archive-coverage-v235; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 11 .* open 11$' "$work/out"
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

fixture claims 11 aaee010acaaa4ccaec204d2a0097f032e2340e11426f2ab3d568260d88515d8d \
    'delimiter_prefix 4 delimiter_tail 4 delimiter_byte 3' \
    's/httparse/scanner/g;s/sf_separator/sf_delimiter/g;s/sf_line_tail/sf_line/g;s/x0_at/x0_pos/g;s/x0_left/x0_remaining/g;s/b3_j/b3_query/g;s/b0_j/b0_scan/g;s/x0_data/x0_buffer/g'

# The hit premise explicitly gives the separator at this position,
# so the double negation follows by projection on both profiles.
mutate 3 '$s/^  /  ¬(/;$s/$/)/'
for version in 235 237; do
    check 0 "archive-coverage-v$version" "$work/changed" "$(digest "$work/changed")"
    grep -q "^total 1 .* projection 1 .* open 0$" "$work/out"
done
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
i=1
while [ "$i" -le "$total" ]; do
    if [ "$i" = 3 ]; then
        # An empty interval cannot rule out a hit.
        mutate 3 '/h4 :/s/x0_start/x0_stop/'
    else
        mutate "$i" '$s/^  /  ¬(/;$s/$/)/'
    fi
    i=$((i+1))
done
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/h4 :/s/¬//'
mutate 2 '/h5 :/s/x0_start ≤/(0 : Int) ≤/'
mutate 3 '/h4 :/s/x0_stop/x0_at/'
mutate 4 '/h3 :/s/(48 : Int)/(47 : Int)/'
mutate 5 '/h3 :/s/¬//'
mutate 6 '/h2 :/s/(4 : Int)/(3 : Int)/'
mutate 7 '/h4 :/s/(32 : Int)/(33 : Int)/'
mutate 8 '/h3 :/s/(10 : Int)/(11 : Int)/'
mutate 9 '/h3 :/s/≠/=/'
mutate 10 '/h3 :/s/x0_at/(0 : Int)/'
mutate 11 '/h3 :/s/(1 : Int)/(2 : Int)/'
reject_changes
change_definition 1 '63s/¬//'
change_definition 2 '63s/x0_start ≤/x0_start </'
change_definition 3 '63s/b0_j < x0_stop/b0_j < x0_start/'
change_definition 4 '138s/(57 : Int)/(56 : Int)/'
change_definition 5 '66s/x0_at + (1 : Int)/x0_at + (2 : Int)/'
change_definition 6 '66s/x0_at + (4 : Int)/x0_at + (5 : Int)/'
change_definition 7 '76s/(32 : Int)/(33 : Int)/'
change_definition 8 '71s/(10 : Int)/(11 : Int)/'
change_definition 9 '71s/(9 : Int)/(13 : Int)/'
change_definition 10 '95s/x0_left - (1 : Int)/x0_left - (2 : Int)/'
change_definition 11 '108s/x0_at - (1 : Int)/x0_at - (2 : Int)/g'
echo 'Verified 11 delimiter, digit and scan claims and their renamings. Refused 22 statement edits and 11 changed definitions.'
