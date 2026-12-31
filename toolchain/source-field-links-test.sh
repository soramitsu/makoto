#!/bin/sh
# Selected statements and original declarations from the independent
# iroha_sccp archive ffc0bd775d3ece1ca080f093a661475ca8987fd24d23d7de0f0753ecbc403175.
set -eu
derive=$1
coverage=archive-coverage-v205
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-field-links.XXXXXXXX")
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
    gzip -dc "$here/maintainer/field-links/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v201 archive-coverage-v203; do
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

fixture claims 8 90bf19fe4144787b9316671037b04162acd7991b043e10ee9d6913d4ff23f46d \
    'field_branch 2 field_pair 2 field_transfer 4' \
    's/light_client_profile/demo/g;s/x0_testnet/x0_network/g;s/t12_0/t99_0/g;s/f_testnet/f_public/g;s/f_ton/f_right/g;s/f_version/f_index/g;s/sf_is_keccak256/sf_accept/g'

# Cross the branch or change a field, a version, the projected
# result, the supplied argument, or one application of the predicate.
mutate 1 '$s/x0_testnet = true/x0_testnet = false/'
mutate 2 '$s/f_testnet := false/f_testnet := true/'
mutate 3 '$s/1 : Int/2 : Int/'
mutate 4 '$s/∧/∨/'
mutate 5 '$s/f_ethereum/f_bsc/'
mutate 6 '$s/56 : Int/57 : Int/'
mutate 7 '$s/130 : Int/129 : Int/'
mutate 8 '$s/f_ton_testnet/f_ton/'
reject_changes

cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '/(h2 : /s/x0_testnet = true/x0_testnet = false/'
mutate 2 '/(h15 : /s/t0_1/t0_0/'
mutate 3 '/(h26 : /s/1 : Int/2 : Int/'
mutate 4 '/(h41 : /s/1 : Int/3 : Int/'
mutate 5 '/(h4 : /s/t0_0/x0_e/'
mutate 6 '/(h30 : /s/cr10/cr8/'
mutate 7 '/(h13 : /s/false = true/true = true/'
mutate 8 '/(h18 : /s/true = true/true = false/'
reject_changes

# A constant antecedent cannot justify selecting a Boolean arm.
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '$s/x0_testnet = true/true = true/'
mutate 2 '$s/x0_testnet = true/false = true/'
mutate 3 '/(h31 : /s/1 : Int/5 : Int/'
mutate 4 '/(h36 : /s/1 : Int/4 : Int/'
mutate 5 '/(h24 : /s/255 : Int/244 : Int/'
mutate 6 '/(h29 : /s/86 : Int/87 : Int/'
mutate 7 '/(h34 : /s/cr12/cr10/'
mutate 8 '/(h39 : /s/130 : Int/131 : Int/'
reject_changes
echo 'Replayed eight record projections before and after renaming and rejected 24 changes.'
