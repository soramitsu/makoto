#!/bin/sh
# Selected statements and original declarations from the independent
# iroha_sccp archive ffc0bd775d3ece1ca080f093a661475ca8987fd24d23d7de0f0753ecbc403175.
set -eu
derive=$1
coverage=archive-coverage-v203
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-dense-bytes.XXXXXXXX")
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
    gzip -dc "$here/maintainer/dense-bytes/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v199 archive-coverage-v201; do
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

fixture claims 10 98d11c356db3eb7ec00338b93848d96d25ee8c4fb3c69ede9db15dba2c4f6464 \
    'dense_prefix 4 dense_word 1 dense_byte 5' \
    's/light_client_profile/sample/g;s/ethereum/first/g;s/sf_byte_of_be/sf_extract/g;s/x0_index/x0_cursor/g;s/x0_active/x0_current/g'

# Tighten the conclusion of every range check.
mutate 1 '$s/18446744073709551615/7/'
for i in 2 3 4 5 6 7 8 9 10; do
    mutate "$i" '$s/255 : Int))$/254 : Int))/; $s/255 : Int)))))$/254 : Int)))))/'
done
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"

# An implication or disjunction cannot replace a conjunction.
mutate 1 '/(h1 : /s/∧/→/g'
mutate 2 '/(h1 : /s/∧/∨/g'
mutate 3 '$s/83 : Int/383 : Int/g'
mutate 4 '/(h1 : /s/255 : Int/256 : Int/g'
mutate 5 '/(h1 : /s/∧/→/g'
mutate 6 '/(h1 : /s/255 : Int/256 : Int/g'
for i in 7 8 9 10; do
    mutate "$i" '/(h2 : /s/≤/≥/2'
done
reject_changes
for i in 2 3 4 5 6; do
    change_definition "$i" '130s/255/511/'
done
change_definition 6 '142s/else (Makoto.Seq.get .*/else (256 : Int)/'
for i in 7 8 9 10; do
    line=$((148 + 5 * (i-7)))
    change_definition "$i" "$line"'s/% (256/% (257/'
    change_definition "$i" "$line"'s/replicate (255/replicate (254/'
    change_definition "$i" "$line"'s/x0_n - (1/x0_n - (2/'
done
echo 'Verified ten range proofs, their renamings and refusals for 38 changes.'
