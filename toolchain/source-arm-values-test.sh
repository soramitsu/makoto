#!/bin/sh
# Selected statements and original declarations from the independent
# iroha_sccp archive ffc0bd775d3ece1ca080f093a661475ca8987fd24d23d7de0f0753ecbc403175.
set -eu
derive=$1
coverage=archive-coverage-v207
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-arm-values.XXXXXXXX")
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
    gzip -dc "$here/maintainer/arm-values/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v203 archive-coverage-v205; do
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

fixture claims 5 0a6b9a7d870d00bfaf6d26fc9ce2163d960167031ab1e57c83021b22d2152e61 \
    'arm_value 5' \
    's/light_client_profile/sample/g;s/x0_index/x0_position/g;s/x0_at/x0_cursor/g;s/x0_p/x0_input/g;s/t1_2/t89_8/g;s/sf_byte_of_/sf_element_/g'

# Drop the false branch from each result.
for i in 1 2 3 4 5; do
    mutate "$i" '$s/t1_2/t1_0/'
done
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"

# The two equalities must use complementary tests of the same guard.
for i in 1 2 3 4 5; do
    mutate "$i" '/t1_2 = t1_1/s/t0_0 = false/t0_0 = true/'
done
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"

# Change a field condition, a nested arm, or the scope of an operand.
mutate 1 '/t22_0 = (decide/s/(8 : Int)/(9 : Int)/'
mutate 2 '/cr9 = (MakotoPkg/s/(8 : Int)/(7 : Int)/'
mutate 3 '/t7_2 = t7_0/s/t6_0 = true/t6_0 = false/'
mutate 4 '/t3_0 = t2_0/s/t0_0 = true/t0_0 = false/'
mutate 5 '/cr21 = (MakotoPkg/s/f_ton_testnet/f_ton/'
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
for i in 1 2 3 4 5; do
    mutate "$i" '/t1_2 = t1_1/s/t1_1/t1_2/'
done
reject_changes
for i in 1 2 3 4 5; do
    line=$((133 + 3 * (i-1)))
    change_definition "$i" "$line"'s/ < (/ ≤ (/'
    change_definition "$i" "$line"'s/ : Int)/1 : Int)/'
done
echo 'Matched five complete conditional return equations and refused thirty changes.'
