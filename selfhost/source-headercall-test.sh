#!/bin/sh
# Selected statements and original declarations from the independent
# httparse archive 82ddec12373e2898f8c51bf87a9ecb2409ec16929a5bb8b398c31e8094355fe6.
set -eu
derive=$1
coverage=archive-coverage-v253
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-headercall.XXXXXXXX")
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
    gzip -dc "$here/maintainer/headercall/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v249 archive-coverage-v251; do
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

fixture claims 13 9fe4e9950d024fa8f02d1e3cdd4306f63bedf42f164669e8af5a527f2b4c3e03 \
    'headercall_line 5 headercall_code 5 headercall_range 3' \
    's/httparse/scanner/g;s/sf_line_tail/sf_next/g;s/sf_header_code/sf_tag/g;s/x0_data/x0_bytes/g;s/x1_pos/x1_offset/g;s/x0_next/x0_stop/g;s/b1_i/b1_value/g;s/cr14/cr90/g;s/cr20/cr40/g'

i=1
while [ "$i" -le "$total" ]; do
    mutate "$i" '$s/^  /  ¬(/;$s/$/)/'
    i=$((i+1))
done
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/h40 :/s/x0_end - x1_pos/x0_end - x0_first/'
mutate 2 '/h55 :/s/cr20.f_length/cr20.f_stop/'
mutate 3 '/h42 :/s/cr14/none/'
mutate 4 '/h66 :/s/true/false/'
mutate 5 '/h52 :/s/(15 : Int)/(14 : Int)/'
mutate 6 '/h52 :/s/(57 : Int)/(58 : Int)/'
mutate 7 '/h43 :/s/true/false/'
mutate 8 '/h69 :/s/(2 : Int)/(3 : Int)/'
mutate 9 '/h72 :/s/false/true/'
mutate 10 '/h46 :/s/x0_v/x0_first/'
mutate 11 '/h73 :/s/(3 : Int)/(2 : Int)/'
mutate 12 '/h44 :/s/some x0_v/some x0_end/'
mutate 13 '/h62 :/s/false/true/'
reject_changes
echo 'Verified thirteen header preconditions with renaming. Refused twenty-six statement edits.'
