#!/bin/sh
# Selected statements and original declarations from the independent
# httparse archive 82ddec12373e2898f8c51bf87a9ecb2409ec16929a5bb8b398c31e8094355fe6.
set -eu
derive=$1
coverage=archive-coverage-v257
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-endscan.XXXXXXXX")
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
    gzip -dc "$here/maintainer/endscan/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v253 archive-coverage-v255; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 7 .* open 7$' "$work/out"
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

fixture claims 7 b4d9e5d9c354fc8a2fb1e0613d7f19d895fad07cca18d6f3164b077bd5f60977 \
    'endscan_failure 5 endscan_done 2' \
    's/httparse/scanner/g;s/T_Response/T_Result/g;s/sf_field_tail/sf_fields/g;s/sf_line_tail/sf_next/g;s/sf_header_code/sf_code/g;s/x0_data/x0_bytes/g;s/x1_pos/x1_offset/g;s/x0_next/x0_stop/g;s/b1_i/b1_value/g;s/cr14/cr90/g;s/cr20/cr40/g'

i=1
while [ "$i" -le "$total" ]; do
    mutate "$i" '$s/^  /  ¬(/;$s/$/)/'
    i=$((i+1))
done
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/h38 :/s/true/false/'
mutate 2 '/h43 :/s/false/true/'
mutate 3 '/h62 :/s/true/false/'
mutate 4 '/h72 :/s/true/false/'
mutate 5 '/h75 :/s/true/false/'
mutate 6 '/h46 :/s/true/false/'
mutate 7 '/h47 :/s/f_chunked := x1_chunked/f_chunked := x1_has_length/'
reject_changes
change_definition 1 '119s/x0_left = (0 : Int)/x0_left = (1 : Int)/'
change_definition 2 '119s/b0_next < (0 : Int)/b0_next < (-1 : Int)/'
change_definition 3 '119s/b1_code = (-1 : Int)/b1_code = (-5 : Int)/'
change_definition 4 '119s/b1_code = (-3 : Int)/b1_code = (-4 : Int)/'
change_definition 5 '119s/b1_code = (-2 : Int)/b1_code = (-4 : Int)/'
change_definition 6 '119s/x0_pos = (x0_end - (2 : Int))/x0_pos = (x0_end - (1 : Int))/'
change_definition 7 '119s/then (-2 : Int) else x0_n/then (-1 : Int) else x0_n/'
echo 'Verified seven scan returns with renaming. Refused fourteen altered statements and seven changed definitions.'
