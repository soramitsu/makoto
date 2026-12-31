#!/bin/sh
# Selected statements and original declarations from the independent
# iroha_sccp archive ffc0bd775d3ece1ca080f093a661475ca8987fd24d23d7de0f0753ecbc403175.
set -eu
derive=$1
coverage=archive-coverage-v201
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-prefix-frame.XXXXXXXX")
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
    gzip -dc "$here/maintainer/prefix-frame/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v197 archive-coverage-v199; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 12 .* open 12$' "$work/out"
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

fixture claims 12 49100f4d53f334a414db27c66d4a11b08e84e245d0d61ea62e9d6e09a05a752d \
    'prefix_entry 4 prefix_step 4 prefix_exit 4' \
    's/light_client_profile/sample/g;s/ethereum/first/g;s/ton/third/g;s/x0_p/x0_input/g;s/x1_i/x1_cursor/g;s/x2_i/x2_cursor/g'

# For each record test the limit, the updated buffer and the exit index.
for start in 1 4 7 10; do
    mutate "$start" '$s/≤ (.* : Int)) ∧/≤ (1 : Int)) ∧/'
    mutate "$((start+1))" '$s/x2_message/x1_message/'
    mutate "$((start+2))" '$s/([0-9][0-9]* : Int))/(1 : Int))/'
done
reject_changes

cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
for start in 1 4 7 10; do
    mutate "$start" '/(h4 : /s/= (0 : Int)/= (1 : Int)/'
    mutate "$((start+1))" '/(h20 : /s/t2_0/x0_i/'
    mutate "$((start+2))" '/(h10 : /s/false/true/'
done
reject_changes

# Keep the source goals unchanged and alter a single guard, base value,
# position, modulus or recursive call in the corresponding equation.
for start in 1 4 7 10; do
    line=$((148 + 5 * ((start-1)/3)))
    change_definition "$start" "$line"'s/if c1 : x0_n = (0 : Int)/if c1 : x0_n = (1 : Int)/'
    change_definition "$start" "$line"'s/replicate (255/replicate (254/'
    change_definition "$((start+1))" "$line"'s/% (256/% (255/'
    change_definition "$((start+1))" "$line"'s/x0_n - (1/x0_n - (2/'
    change_definition "$((start+1))" "$line"'s/x0_n ≤ (/x0_n < (/'
done
echo 'Replayed 12 record prefix proofs with renaming and refused 44 changed inputs.'
