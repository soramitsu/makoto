#!/bin/sh
# Selected statements and original declarations from the independent
# percent_encoding archive 69b6b554cb70fd2cb5b27e59d08f2bbcf364237d3f09327f1d722a8d00ca264a.
set -eu
derive=$1
coverage=archive-coverage-v219
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-codec.XXXXXXXX")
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
    gzip -dc "$here/maintainer/codec/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v215 archive-coverage-v217; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 8 .* open 8$' "$work/out"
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

fixture claims 8 396a2e25b34dd5bef093764fcce2233cbbecc821db3cf6beba039148e261f759 \
    'codec_encoded 2 codec_encodes 2 codec_decoded 2 codec_decodes 2' \
    's/percent_encoding/url/g;s/sf_encodes/sf_emit/g;s/sf_decodes/sf_read/g;s/T_AsciiSet/T_Table/g;s/b0_n/b0_size/g;s/b1_i/b1_index/g;s/x0_input/x0_raw/g;s/x0_set/x0_members/g'

# Check both directions of the claimed length and buffer relations.
i=1
while [ "$i" -lt "$total" ]; do
    mutate "$i" 's/^/¬(/;s/$/)/'
    i=$((i+1))
    mutate "$i" 's/^¬(//;s/)$//'
    i=$((i+1))
done
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 's/(4 : Int)/(3 : Int)/'
mutate 2 's/(2 : Int)/(4 : Int)/'
mutate 3 's/(67 : Int)/(99 : Int)/g'
mutate 4 's/List.replicate (3/List.replicate (4/g'
mutate 5 's/(52 : Int)/(88 : Int)/g'
mutate 6 's/(49 : Int)/(256 : Int)/g'
mutate 7 's/(65 : Int)/(66 : Int)/g'
mutate 8 's/b1_i < /b1_i > /'
reject_changes
change_definition 1 '14s/128 : Int/127 : Int/'
change_definition 2 '17s/(3 : Int)/(2 : Int)/'
change_definition 1 '20s/(255 : Int)/(254 : Int)/'
change_definition 3 '25s/(55 : Int)/(87 : Int)/'
change_definition 3 '28s/(37 : Int)/(38 : Int)/'
change_definition 4 '31s/then True/then False/'
change_definition 5 '36s/48 : Int/49 : Int/'
change_definition 6 '39s/37 : Int/38 : Int/'
change_definition 7 '42s/(3 : Int)/(2 : Int)/'
change_definition 7 '45s/(255 : Int)/(254 : Int)/'
change_definition 6 '50s/(3 : Int)/(2 : Int)/'
change_definition 8 '55s/(0 : Int)/(1 : Int)/'
change_definition 8 '58s/then True/then False/'
echo 'Checked eight codec examples and their renamings. Refused 16 altered claims and 13 changed equations.'
