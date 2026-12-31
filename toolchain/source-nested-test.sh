#!/bin/sh
# Selected statements and original declarations from the independent
# iroha_sccp archive ffc0bd775d3ece1ca080f093a661475ca8987fd24d23d7de0f0753ecbc403175.
set -eu
derive=$1
coverage=archive-coverage-v211
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-nested.XXXXXXXX")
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
    gzip -dc "$here/maintainer/nested/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v207 archive-coverage-v209; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 6 .* open 6$' "$work/out"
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

fixture claims 6 c499cba8971edd98f3c413d5245126817d7523fb12bd3aeedb8c78db375c57ab \
    'nested_shape 5 nested_unequal 1' \
    's/light_client_profile/layout/g;s/f_version/f_count/g;s/f_profile_hash/f_bytes/g;s/f_ton/f_other/g;s/T_Selection/T_Pair/g;s/T_Active/T_Table/g'

# Each individual bound and the direction of the conclusion matters.
mutate 1 's/4294967295/0/'
mutate 2 's/2864434397/4294967296/g'
mutate 3 's/replicate (32/replicate (31/g'
mutate 4 's/255 : Int/0 : Int/g'
mutate 5 's/4294967295/2864434396/g'
mutate 6 's/2864434397/1/g'
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
# The second pass must use the selected value in each occurrence,
# even when all other literals and their type names still match.
mutate 1 's/231 : Int/256 : Int/g'
mutate 2 's/\.f_version/.f_missing/g'
mutate 3 's/(0 : Int) ≤ w0/(1 : Int) ≤ w0/g'
mutate 4 's/\.f_profile_hash/.f_other/g'
mutate 5 's/ = (32 : Int)/ = (33 : Int)/g'
mutate 6 's/^¬//'
reject_changes
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 's/(32 : Int)) →/(33 : Int)) →/g'
mutate 2 's/ ≤ (4294967295 : Int)/ = (4294967295 : Int)/'
mutate 3 's/replicate (32 : Nat) (0 : Int)/replicate (32 : Nat) (256 : Int)/g'
mutate 4 's/\.f_version/.f_/g'
mutate 5 's/\.f_ethereum/.f_unknown/g'
mutate 6 's/\.f_version/.f_missing/g'
reject_changes
echo 'Replayed six nested record claims and their renamings. Refused 18 changes.'
