#!/bin/sh
# Selected statements and original declarations from the independent
# percent_encoding archive 69b6b554cb70fd2cb5b27e59d08f2bbcf364237d3f09327f1d722a8d00ca264a.
set -eu
derive=$1
coverage=archive-coverage-v233
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-batch.XXXXXXXX")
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
    gzip -dc "$here/maintainer/batch/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v229 archive-coverage-v231; do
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

fixture claims 10 1353df25492d6c4e2622de40fa6077450a9eb36e8d101af45cf88dc3232a88ca \
    'batch_size 3 batch_buffer 3 batch_lengths 2 batch_preserved 2' \
    's/percent_encoding/component/g;s/sf_escapes/sf_member/g;s/sf_encoded_size/sf_total/g;s/sf_decodes/sf_decoded/g;s/T_AsciiSet/T_Table/g;s/x0_input/x0_data/g;s/b0_n/b0_size/g;s/b1_i/b1_index/g;s/x1_text/x1_result/g'

i=1
while [ "$i" -le "$total" ]; do
    mutate "$i" '$s/^  /  ¬(/;$s/$/)/'
    i=$((i+1))
done
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/h66 :/s/17 : Nat/16 : Nat/'
mutate 2 '/h72 :/s/cw40_0/x0_text/'
mutate 3 '/h160 :/s/ > / < /'
mutate 4 '/h161 :/s/cw99_0/x0_back/'
mutate 5 '/h106 :/s/≤/≥/'
mutate 6 '/h107 :/s/cw67_0/x0_out/'
mutate 7 '/h38 :/s/x0_escaped_text/x0_input/g'
mutate 8 '/h44 :/s/73 : Int/74 : Int/'
mutate 9 '/h63 :/s/\[\]/[(1 : Int)]/'
mutate 10 '/h62 :/s/73 : Int/74 : Int/'
reject_changes
change_definition 1 '20s/(1 : Int)/(2 : Int)/'
change_definition 2 '25s/55 : Int/87 : Int/'
change_definition 3 '50s/(3 : Int)/(2 : Int)/'
change_definition 4 '58s/then True/then False/'
change_definition 5 '39s/37 : Int/38 : Int/'
change_definition 6 '55s/(0 : Int)/(1 : Int)/'
change_definition 7 '17s/(3 : Int)/(2 : Int)/'
change_definition 8 '31s/then True/then False/'
change_definition 9 '50s/(0 : Int)/(1 : Int)/'
change_definition 10 '58s/then True/then False/'
echo 'Verified ten returned lengths and buffers with renaming. Refused 20 changed statements and ten changed declarations.'
