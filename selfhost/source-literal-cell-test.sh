#!/bin/sh
# Selected statements and original declarations from the independent
# curve25519_dalek archive 0c42b48521dc05a3ec17b488e2b655be1bf716be1d0242054d5236e6612cd2af.
set -eu
derive=$1
coverage=archive-coverage-v195
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-literal-cell.XXXXXXXX")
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
    gzip -dc "$here/maintainer/literal-cell/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v189 archive-coverage-v193; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 4 .* open 4$' "$work/out"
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

fixture claims 4 c2d5f3a45eaa2350e78611c2239b97c3b023b10b1ce857687cea79750a5984ae \
    'literal_read 2 literal_refusal 2' \
    's/edwards/example/g;s/sf_canonical_encoding/sf_accept/g;s/x0_b/x0_bytes/g;s/t111_0/t901_0/g'

# Use a tighter bound or a different array than the returned one.
mutate 1 '$s/< (32 : Int)/< (31 : Int)/'
mutate 2 '$s/< (128 : Int)/< (127 : Int)/'
mutate 3 '$s/x0_high/x0_b/'
mutate 4 '$s/x0_low/x0_b/'
reject_changes

# Keep the original goal but remove the crucial bound or literal.
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/h173 :/s/(31 : Int)/(63 : Int)/'
mutate 2 '/h244 :/s/(128 : Int)/(129 : Int)/'
mutate 3 '/h222 :/s/(0 : Int), (128 : Int)]/(255 : Int), (128 : Int)]/'
mutate 4 '/h222 :/s/(0 : Int), (0 : Int)]/(255 : Int), (0 : Int)]/'
reject_changes

# A conditional bound cannot serve as an unconditional premise.
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/h173 :/s/h173 : /h173 : False → /'
mutate 2 '/h244 :/s/h244 : /h244 : False → /'
mutate 3 '/h222 :/s/h222 : /h222 : False → /'
mutate 4 '/h222 :/s/h222 : /h222 : False → /'
reject_changes

change_definition 3 's/∧ ((Makoto.Seq.get x0_b (30 : Int))/∨ ((Makoto.Seq.get x0_b (30 : Int))/'
change_definition 4 's/(30 : Int)) = (255 : Int)/(30 : Int)) = (0 : Int)/'
change_definition 3 's/¬(/(/'
change_definition 4 '/^def /,+1p'
echo 'Four array reads and predicates passed with renamed binders. Sixteen mutations remained open.'
