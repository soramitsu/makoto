#!/bin/sh
# Selected statements and original declarations from the independent
# httparse archive 82ddec12373e2898f8c51bf87a9ecb2409ec16929a5bb8b398c31e8094355fe6.
set -eu
derive=$1
coverage=archive-coverage-v249
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-status.XXXXXXXX")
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
    gzip -dc "$here/maintainer/status/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v245 archive-coverage-v247; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 5 .* open 5$' "$work/out"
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

fixture claims 5 5161e5d1345c60ee414fa081f2f4c0c28fc3970834267b6987ad8728476dc19f \
    'status_response 4 status_payload 1' \
    's/httparse/scanner/g;s/http_status/protocol/g;s/sf_status_ok/sf_valid/g;s/sf_status_value/sf_code/g;s/sf_status_digits/sf_digits/g;s/x0_data/x0_bytes/g;s/x0_first/x0_stop/g;s/x0_status/x0_result/g;s/b0_code/b0_value/g;s/cr33/cr72/g'

i=1
while [ "$i" -le "$total" ]; do
    mutate "$i" '$s/^  /  ¬(/;$s/$/)/'
    i=$((i+1))
done
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/h44 :/s/(12 : Int)/(11 : Int)/'
mutate 2 '/h55 :/s/(12 : Int)/(13 : Int)/'
mutate 3 '/h65 :/s/(599 : Int)/(598 : Int)/'
mutate 4 '/h66 :/s/false/true/'
mutate 5 '/h63 :/s/t22_0/x0_status/'
reject_changes
change_definition 1 '132s/(13 : Int)/(12 : Int)/'
change_definition 2 '57s/(57 : Int)/(56 : Int)/'
change_definition 3 '129s/(100 : Int)/(10 : Int)/'
change_definition 4 '132s/(599 : Int)/(499 : Int)/'
change_definition 5 '129s/(11 : Int)/(12 : Int)/'
echo 'Verified five status-code claims with renaming. Refused ten statement edits and five changed definitions.'
