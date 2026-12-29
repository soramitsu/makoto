#!/bin/sh
# Fifteen statements and the original declarations from the independent
# ChaCha20 archive 9074344fea74b2d588da4a8748cc53742c18ae5094170205ffc34619cfe4b986.
set -eu
derive=$1
coverage=archive-coverage-v189
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-quarter.XXXXXXXX")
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
    grep -q ' aggregate_equal 1 ' "$work/out"
    grep -q " $labels " "$work/out"
    grep -q ' quarter_step 1 quarter_result 1 quarter_suffix 1 ' "$work/out"
}

pack() {
    printf '%s\000%s\000' "$(cat "$work/key$1")" "$(cat "$2")"
}

fixture() {
    total=$2
    pin=$3
    labels=$4
    gzip -dc "$here/maintainer/quarter/$1.gz" > "$work/claims"
    test "$(digest "$work/claims")" = "$pin"
    for old in archive-coverage-v183 archive-coverage-v187; do
        check 3 "$old" "$work/claims" "$pin"
        grep -q '^total 15 .* aggregate_equal 1 .* open 14$' "$work/out"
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

fixture claims 15 ae9b0f30cdfb9accb8a74fb1ddeb6af438c3f0301c6dff29bb5c8b44955eaee1 \
    'quarter_initial 3 quarter_output 4 quarter_update 3 quarter_finish 1' \
    's/chacha20::/changed::/g;s/m_chacha20/m_indexed/g;s/sf_little/sf_load/g;s/sf_rotl/sf_rotate/g;s/sf_rounds/sf_step/g;s/sf_keyed/sf_seed/g;s/sf_extended/sf_append/g;s/sf_stored/sf_put/g;s/sf_subkey_bytes/sf_compact/g;s/sf_block_bytes/sf_all/g;s/sf_starting/sf_prepare/g;s/x0_initial/x0_start/g;s/x0_key/x0_material/g;s/x0_counter/x0_count/g;s/x2_out/x2_dest/g;s/b3_s/b3_last/g;s/b16_b/b16_word/g;s/b0_k/b0_rest/g'

# Change each conclusion while preserving its identifier, declaration
# block and assumptions. Recompute the pin, then also test a stale pin.
mutate 1 '$s/= (16 : Int)/= (15 : Int)/'
mutate 2 '$s/= (16 : Int)/= (15 : Int)/'
mutate 3 '$s/= (16 : Int)/= (15 : Int)/'
mutate 4 '$s/255 : Int))))$/0 : Int))))/'
mutate 5 '$s/255 : Int))$/0 : Int))/'
mutate 6 '$s/= (32 : Int)/= (31 : Int)/'
mutate 7 '$s/= (64 : Int)/= (63 : Int)/'
mutate 8 '$s/= (16 : Int)/= (15 : Int)/'
mutate 9 '$s/x2_i/x1_i/'
mutate 10 '$s/80 : Int/79 : Int/'
mutate 11 '$s/x2_i/x1_i/'
mutate 12 '$s/x5_i/x4_i/'
mutate 13 '$s/x2_i/x1_i/'
mutate 14 '$s/x0_at/(x0_at + (1 : Int))/'
mutate 15 '$s/91 : Int/92 : Int/'
reject_changes

# Keep the goals intact and change a domain, data dependency,
# rotation argument, counter, store divisor or frame condition.
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate 1 '3s/80 : Int/82 : Int/'
mutate 2 '3s/8 : Int/10 : Int/'
mutate 3 '2s/32 : Int/33 : Int/g'
mutate 4 '3s/4294967295/8589934591/'
mutate 5 '2s/4294967295/8589934591/'
mutate 6 '3s/8 : Int/10 : Int/'
mutate 7 '4s/16 : Int/18 : Int/'
mutate 8 '4s/4294967295/8589934591/'
mutate 9 '64s/t11_0 + t13_0/t11_0 - t13_0/'
mutate 10 '53s/false/true/'
mutate 11 '17s/12 : Int/11 : Int/'
mutate 12 '36s/8 : Int/7 : Int/'
mutate 13 '101s/7 : Int/6 : Int/'
mutate 14 '46s/16777216/8388608/'
mutate 15 '29s/64 : Int/65 : Int/'
reject_changes

# Rebind the same claims to altered definitions, leaving each
# identifier and the statement itself untouched.
change_definition 1 '11s/false/true/'
change_definition 1 '14s/(80 : Int)/(79 : Int)/'
change_definition 2 '8s/false/true/'
change_definition 2 '19s/16 : Nat/15 : Nat/'
change_definition 3 '24s/11 : Int/10 : Int/'
change_definition 6 '32s/32 : Nat/31 : Nat/'
change_definition 7 '37s/64 : Nat/63 : Nat/'
change_definition 8 '19s/16 : Nat/15 : Nat/'
change_definition 9 '29s/16777216/8388608/'
change_definition 9 '37s/4294967296/4294967295/'
change_definition 10 '42s/15 : Int/14 : Int/'
change_definition 11 '24s/11 : Int/10 : Int/'
change_definition 12 '32s/(8 : Int) \*/(7 : Int) */'
change_definition 13 '14s/(7 : Int)/(6 : Int)/'
change_definition 14 '29s/16777216/8388608/'

echo "Word-array refinements, updates and suffix preservation checked with $coverage."
