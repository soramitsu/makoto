#!/bin/sh
# Selected records from the independent export_identity_inventory
# archives in their original order, with the full declaration blocks.
# HKDF   2e7f40e33f05190d16e9c60c3c56435f190454f0c186f0278894c6016b1f0846
# PBKDF2 daaa05785170a7936fd2d8fb458a94c01d7f43ebceaa7b87560441611a0b4db1
set -eu
derive=$1
coverage=archive-coverage-v187
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-linked-wide.XXXXXXXX")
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
    gzip -dc "$here/maintainer/linked-wide/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    check 3 archive-coverage-v185 "$work/claims" "$pin"
    grep -q "^total $total .* open $total$" "$work/out"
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

fixture hkdf 21 917b99a05741a69d47368e96381967a43e6be764b6dd13c4550f5c2df4e5a8d1 \
    'linked_wide_terms 18 linked_wide_returns 3' \
    's/m_hmac/m_nested/g;s/m_sha1/m_narrow/g;s/m_sha2/m_middle/g;s/m_sha512/m_large/g;s/sf_block_digest/sf_measure/g;s/sf_finished/sf_result/g;s/sf_keyed_mac/sf_direct/g;s/sf_mac/sf_apply/g;s/sf_padded/sf_filled/g;s/f_outer_pad/f_external/g;s/x0_key/x0_material/g;s/x0_digest/x0_computed/g;s/x0_accepted/x0_success/g;s/hmac::/other::/g'

# Change the conclusion of every selected record independently.
mutate 1 '$s/= (32 : Int)/= (31 : Int)/'
mutate 2 '$s/255 : Int/0 : Int/'
mutate 3 '$s/= (32 : Int)/= (31 : Int)/'
mutate 4 '$s/= (32 : Int)/= (31 : Int)/'
mutate 5 '$s/x0_key/x2_digest/'
mutate 6 '$s/x0_i/(1 : Int)/'
mutate 7 '$s/x0_i/(1 : Int)/'
mutate 8 '$s/54 : Int/55 : Int/'
mutate 9 '$s/92 : Int/93 : Int/'
mutate 10 '$s/64 : Int/63 : Int/'
mutate 11 '$s/64 : Int/63 : Int/'
mutate 12 '$s/x0_message/x0_key/'
mutate 13 '$s/true/false/'
mutate 14 '$s/true/false/'
mutate 15 '$s/true/false/'
mutate 16 '$s/true/false/'
mutate 17 '$s/64 : Int/63 : Int/'
mutate 18 '$s/64 : Int/63 : Int/'
mutate 19 '$s/x0_message/x0_key/'
mutate 20 '$s/true/false/'
mutate 21 '$s/true/false/'
reject_changes
change_definition 1 '261s/32 : Int/31 : Int/'
change_definition 5 '264s/64 : Int/63 : Int/'
change_definition 12 '267s/92 : Int/93 : Int/'

# The second claim needs only its three local assumptions. Isolate
# it under empty namespace wrappers padded with blank space to
# exercise both ends of the supported declaration length range.
head -n 6 "$work/defs" > "$work/start"
tail -n 3 "$work/defs" > "$work/finish"
base=$(cat "$work/start" "$work/finish" | wc -c)
extent() {
    cat "$work/start" > "$work/edge"
    printf '%*s' "$(($1-base))" '' >> "$work/edge"
    cat "$work/finish" >> "$work/edge"
    test "$(wc -c < "$work/edge")" -eq "$1"
    printf '\000' >> "$work/edge"
    pack 2 "$work/2" >> "$work/edge"
    edge_pin=$(digest "$work/edge")
    check "$2" archive-coverage-v185 "$work/edge" "$edge_pin"
    check "$3" "$coverage" "$work/edge" "$edge_pin"
    grep -q " $4 " "$work/out"
}
extent 65535 0 0 'linked_terms 1'
extent 65536 3 0 'linked_wide_terms 1'
extent 131071 3 0 'linked_wide_terms 1'
extent 131072 3 3 'linked_wide_terms 0'

fixture pbkdf2 3 eb963563ec14ecce66a9dc5b8aff2f05a8fedb89816046c52f65e584062cdbe1 \
    'paired_limits 2 paired_length_example 1' \
    's/m_pbkdf2/m_bounds/g;s/sf_max_iterations/sf_upper/g;s/sf_max_output/sf_capacity/g;s/x0_iterations/x0_rounds/g;s/x0_output/x0_dest/g;s/x1_kept/x1_preserved/g;s/x0_zero/x0_failure/g;s/pbkdf2::/range::/g'
mutate 1 '$s/false/true/'
mutate 2 '$s/true/false/'
mutate 3 '$s/5 : Int/6 : Int/'
reject_changes
for i in 1 2 3; do
    change_definition "$i" 's/(10000000 : Int)/(0 : Int)/'
    change_definition "$i" 's/(16320 : Int)/(1 : Int)/'
done

# Test the short-circuit conditions, the two length-preserving
# writes and the refusal clause separately from the goal changes.
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '9s/10000000/10000001/'
mutate 2 '47s/x0_output/x0_password/'
mutate 3 '31s/cr10 = true/cr10 = false/'
reject_changes

echo "Wide linked claims, range checks and refusal example checked with $coverage."
