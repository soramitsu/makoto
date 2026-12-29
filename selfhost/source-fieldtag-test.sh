#!/bin/sh
# Selected statements and original declarations from the independent
# httparse archive 82ddec12373e2898f8c51bf87a9ecb2409ec16929a5bb8b398c31e8094355fe6.
set -eu
derive=$1
coverage=archive-coverage-v255
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-fieldtag.XXXXXXXX")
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
    gzip -dc "$here/maintainer/fieldtag/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v251 archive-coverage-v253; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 13 .* open 13$' "$work/out"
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
    count=$1
    check 3 "$coverage" "$work/changed" "$(digest "$work/changed")"
    grep -q "^total $count .* open $count$" "$work/out"
    check 1 "$coverage" "$work/changed" "$pin"
}

start_batch() {
    sed "$1" "$work/defs" > "$work/changed"
    if [ -n "$1" ] && cmp -s "$work/defs" "$work/changed"; then exit 1; fi
    printf '\000' >> "$work/changed"
}

changed_equation() {
    start_batch "$1"
    shift
    for item do pack "$item" "$work/$item" >> "$work/changed"; done
    reject_changes "$#"
}

fixture claims 13 c02dcfccb156c7df0e611e24ab10ec98d29796f39032ff1532b9a9c6bb332944 \
    'header_digits 1 header_coding 1 header_value 8 header_invalid 1 header_span 1 header_result 1' \
    's/httparse/example/g;s/T_Field/T_Message/g;s/sf_/sf_body_/g;s/x0_/x0_arg_/g;s/b3_n/b7_result/g;s/cr6/cr96/g'

# Change the first comparison string on both sides. The proof must
# depend on the operand equality and the length established by the contract.
start_batch '113s/(99 : Int)/(98 : Int)/'
for i in 1 2 3 4 5 6 7 8 9 10; do
    mutate "$i" '8s/(99 : Int)/(98 : Int)/'
done
for i in 11 12 13; do pack "$i" "$work/$i" >> "$work/changed"; done
positive "$work/changed"

# Change each reached result branch, record projection or field bound.
start_batch ''
mutate 1 '$s/(-1 : Int)/(-7 : Int)/'
mutate 2 '$s/(14 : Int)/(15 : Int)/'
mutate 3 '$s/t3_0\.f_length/(t3_0.f_length + (1 : Int))/'
mutate 4 '$s/(-1 : Int)/(-7 : Int)/'
mutate 5 '$s/(-3 : Int)/(-7 : Int)/'
mutate 6 '$s/(-1 : Int)/(-7 : Int)/'
mutate 7 '$s/(49 : Int)/(50 : Int)/'
mutate 8 '$s/(-2 : Int)/(-7 : Int)/'
mutate 9 '$s/(-1 : Int)/(-7 : Int)/'
mutate 10 '$s/(-4 : Int)/(-7 : Int)/'
mutate 11 '$s/(-1 : Int)/(-7 : Int)/'
mutate 12 '$s/(15 : Int)/(16 : Int)/'
mutate 13 '$s/(-4 : Int)/(-7 : Int)/'
reject_changes 13

start_batch ''
mutate 1 '/h27 :/s/false/true/'
mutate 2 '/h24 :/s/(57 : Int)/(58 : Int)/'
mutate 3 '/h30 :/s/t2_0 = x0_v/t2_0 = (x0_v + (1 : Int))/'
mutate 4 '/h28 :/s/true/false/'
mutate 5 '/h29 :/s/f_kind := (2/f_kind := (3/'
mutate 6 '/h47 :/s/= t11_1/= (!t11_1)/'
mutate 7 '/h33 :/s/(7 : Int)/(8 : Int)/'
mutate 8 '/h42 :/s/x0_stop x0_coding/x0_start x0_coding/'
mutate 9 '/h41 :/s/= t16_0/= (!t16_0)/'
mutate 10 '/h37 :/s/= cr39/= (!cr39)/'
mutate 11 '/h29 :/s/true/false/'
mutate 12 '/h46 :/s/f_start = x0_start/f_start = x0_stop/'
mutate 13 '/h34 :/s/x0_data t9_0/x0_data x0_colon/'
reject_changes 13

start_batch ''
for i in 1 2 3 4 5 6 7 8 9 10 11 12 13; do mutate "$i" '1s/x0_pos/x0_data/'; done
reject_changes 13
start_batch ''
for i in 1 3 4 5 6 8 9 10; do mutate "$i" '8s/(99 : Int)/(98 : Int)/'; done
reject_changes 8

changed_equation '29s/Int/Bool/' 1 2 3 4 5 6 7 8 9 10 11 12 13
changed_equation '28,36H;$G' 1 2 3 4 5 6 7 8 9 10 11 12 13
changed_equation '113s/(-4 : Int)/(-5 : Int)/' 1 3 4 5 6 8 9 10
changed_equation '113s/≥ (8 : Int)/≥ (9 : Int)/' 1 3 4 5 6 8 9 10
changed_equation '113s/sf_eq_value/sf_termless/g' 1 3 4 5 6 8 9 10
changed_equation '113s/sf_decimal_value/sf_trim_stop/g' 1 3
changed_equation '116s/(58 : Int)/(59 : Int)/' 11 13
changed_equation '116s/ - (1 : Int)/ - (2 : Int)/g' 11 13
echo 'Verified 13 field claims with renamed symbols and a consistent new literal. Refused 103 changed statements and declarations.'
