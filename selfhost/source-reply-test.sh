#!/bin/sh
# Selected statements and original declarations from the independent
# httparse archive 82ddec12373e2898f8c51bf87a9ecb2409ec16929a5bb8b398c31e8094355fe6.
set -eu
derive=$1
coverage=archive-coverage-v247
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-reply.XXXXXXXX")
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
    gzip -dc "$here/maintainer/reply/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v243 archive-coverage-v245; do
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

fixture claims 13 774a324b8f2f8d84ca3765531c6f087fea6e6bbaa620fd18d0d85deb7eac00fa \
    'reply_ranges 4 reply_framing 5 reply_record 4' \
    's/httparse/parser/g;s/T_Response/T_Head/g;s/sf_status_ok/sf_status_valid/g;s/sf_header_tail/sf_end/g;s/sf_framing_digit/sf_number/g;s/x0_end/x0_stop/g;s/x0_used/x0_total/g;s/b3_h/b3_record/g;s/b0_h/b0_result/g;s/cr29/cr88/g'

i=1
while [ "$i" -le "$total" ]; do
    mutate "$i" '$s/^  /  ¬(/;$s/$/)/'
    i=$((i+1))
done
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/h8 :/s/(16 : Int)/(17 : Int)/'
mutate 2 '/h19 :/s/false/true/'
mutate 3 '/h26 :/s/</≤/'
mutate 4 '/h17 :/s/(13 : Int)/(12 : Int)/'
mutate 5 '/h22 :/s/x0_n/t6_0/'
mutate 6 '/h32 :/s/false/true/'
mutate 7 '/h43 :/s/false/true/'
mutate 8 '/h30 :/s/(2 : Int)/(1 : Int)/'
mutate 9 '/h52 :/s/(128 : Int)/(129 : Int)/g'
mutate 10 '/h48 :/s/t12_0/x0_status/'
mutate 11 '/h51 :/s/(35 : Int)/(34 : Int)/'
mutate 12 '/h27 :/s/¬//'
mutate 13 '/h51 :/s/(2 : Int)/(1 : Int)/'
reject_changes
change_definition 1 '135s/(16 : Int)/(15 : Int)/'
change_definition 2 '135s/(-1 : Int)/(-3 : Int)/g'
change_definition 4 '60s/(13 : Int)/(10 : Int)/'
change_definition 6 '132s/x0_first ≥ (13 : Int)/x0_first ≥ (-1 : Int)/'
change_definition 7 '135s/sf_status_ok/sf_header_tail/g'
change_definition 9 '135s/(128 : Int)/(127 : Int)/'
echo 'Verified 13 response claims with renaming. Refused 26 statement edits and six changed definitions.'
