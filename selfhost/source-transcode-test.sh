#!/bin/sh
# Selected statements and original declarations from the independent
# percent_encoding archive 69b6b554cb70fd2cb5b27e59d08f2bbcf364237d3f09327f1d722a8d00ca264a.
set -eu
derive=$1
coverage=archive-coverage-v227
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-transcode.XXXXXXXX")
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
    gzip -dc "$here/maintainer/transcode/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v223 archive-coverage-v225; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 23 .* open 23$' "$work/out"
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

fixture claims 23 34eb3bc148f079e00afc6c7c0d8e5afa74a7cca6f9a3f729689635941221942f \
    'transcode_size 3 transcode_start 5 transcode_room 5 transcode_loop 4 transcode_point 2 transcode_put 4' \
    's/percent_encoding/component/g;s/sf_escapes/sf_member/g;s/sf_placed/sf_wrote/g;s/T_AsciiSet/T_Table/g;s/x1_i/x1_index/g;s/x1_output/x1_buffer/g;s/b0_n/b0_count/g;s/b1_i/b1_byte/g;s/b2_p/b2_pos/g;s/b3_p/b3_index/g'

i=1
while [ "$i" -le "$total" ]; do
    mutate "$i" '$s/^  /  ¬(/;$s/$/)/'
    i=$((i+1))
done
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
# The initial cursor is zero. Substituting it for the running cursor
# still proves that adding one fits, even before this profile.
mutate 16 '/h53 :/s/x1_j/x0_j/'
for version in 225 227; do
    check 0 "archive-coverage-v$version" "$work/changed" "$(digest "$work/changed")"
    grep -q "^total 1 .* projection 1 .* open 0$" "$work/out"
done
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/h5 :/s/(0 : Int)/(1 : Int)/'
mutate 2 '/h38 :/s/x1_size/x0_size/'
mutate 3 '/h15 :/s/false/true/'
mutate 4 '/h7 :/s/false/true/'
mutate 5 '/h17 :/s/true/false/'
mutate 6 '/h12 :/s/t1_0/t3_0/'
mutate 7 '/h20 :/s/(0 : Int)/(1 : Int)/'
mutate 8 '/h18 :/s/(0 : Int)/(1 : Int)/'
mutate 9 '/h72 :/s/x2_j/x3_j/'
mutate 10 '/h61 :/s/cw27_0/cw23_0/'
mutate 11 '/h62 :/s/(1 : Int)/(3 : Int)/'
mutate 12 '/h47 :/s/true/false/'
mutate 13 '/h36 :/s/≤/≥/'
mutate 14 '/h26 :/s/x0_size ≤/x0_size ≥/'
mutate 15 '/h47 :/s/false/true/'
mutate 16 '/h53 :/s/x1_j/(18446744073709551615 : Int)/'
mutate 17 '/h35 :/s/x1_j/x1_i/'
mutate 18 '/h12 :/s/≠/=/'
mutate 19 '/h31 :/s/(2 : Int)/(1 : Int)/'
mutate 20 '/h36 :/s/16/15/'
mutate 21 '/h9 :/s/x0_j/x0_i/'
mutate 22 '/h17 :/s/t0_0/t1_0/'
mutate 23 '/h6 :/s/x0_j/(0 : Int)/'
reject_changes
change_definition 1 '20s/(1 : Int)/(2 : Int)/'
change_definition 2 '17s/(3 : Int)/(2 : Int)/'
change_definition 4 '31s/then True/then False/'
change_definition 6 '14s/(128 : Int)/(127 : Int)/'
change_definition 8 '28s/(37 : Int)/(38 : Int)/'
change_definition 11 '17s/(3 : Int)/(4 : Int)/'
change_definition 13 '20s/(1 : Int)/(2 : Int)/'
change_definition 18 '14s/≠/=/'
change_definition 20 '25s/(55 : Int)/(87 : Int)/'
change_definition 22 '31s/then True/then False/'
change_definition 23 '58s/then True/then False/'
echo 'Verified 23 byte sizing, writing and loop claims with renaming. Refused 46 changed statements and 11 changed equations.'
