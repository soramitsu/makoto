#!/bin/sh
# Selected statements and original declarations from the independent
# percent_encoding archive 69b6b554cb70fd2cb5b27e59d08f2bbcf364237d3f09327f1d722a8d00ca264a.
set -eu
derive=$1
coverage=archive-coverage-v217
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-byte-domain.XXXXXXXX")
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
    gzip -dc "$here/maintainer/byte-domain/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v213 archive-coverage-v215; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 14 .* open 14$' "$work/out"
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

fixture claims 14 88e7a2877817685347a3d236e20a46fad402dd90e03c345c046544fc27c50801 \
    'truth_all 7 truth_counter 7' \
    's/percent_encoding/codec/g;s/sf_escapes/sf_contains/g;s/T_AsciiSet/T_Table/g;s/b0_b/b0_index/g;s/x0_set/x0_raw/g;s/x0_byte/x0_key/g'

# Restricting the negated claim to the ASCII interval leaves a
# counterexample at byte zero. The earlier ground evaluator already
# proves this smaller claim. The empty interval below has no witness.
sed 's/256 : Int/128 : Int/' "$work/2" > "$work/edit"
cat "$work/changed" > "$work/ascii"
pack 2 "$work/edit" >> "$work/ascii"
check 0 archive-coverage-v213 "$work/ascii" "$(digest "$work/ascii")"
grep -q "^total 1 .* wide 1 .* open 0$" "$work/out"
check 0 "$coverage" "$work/ascii" "$(digest "$work/ascii")"
grep -q "^total 1 .* wide 1 .* open 0$" "$work/out"

# Every adjacent pair is a true universal followed by a true
# negated universal on a different candidate table. Reverse both.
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

# In particular, an unsupported predicate never counts as a
# counterexample, even if an earlier part of the formula is false.
mutate 1 's/256 : Int/257 : Int/'
mutate 2 's/256 : Int/0 : Int/'
mutate 3 's/127 : Int/126 : Int/'
mutate 4 's/sf_escapes/sf_missing/'
mutate 5 's/122 : Int/123 : Int/'
mutate 6 's/97 : Int/-97 : Int/'
mutate 7 's/(3 : Int)/(4 : Int)/'
mutate 8 's/b0_b =/b1_b =/'
mutate 9 's/(3 : Int)/(4 : Int)/'
mutate 10 's/≠/>=/'
mutate 11 's/∨/∧/'
mutate 12 's/f_members/f_missing/'
mutate 13 's/128 : Int/129 : Int/'
mutate 14 's/(0 : Int), //'
reject_changes
change_definition 1 '8s/List Int/Int/'
change_definition 2 '13s/T_AsciiSet/T_Unknown/'
change_definition 3 '14s/128 : Int/127 : Int/'
change_definition 4 '14s/≠/=/'
change_definition 5 '14s/∨/∧/'
change_definition 6 '14s/x0_set.f_members/x0_set.f_other/'
echo 'Replayed 14 byte predicates and their renamings. Refused 14 reversed claims, 14 changed formulas and six changed declarations.'
