#!/bin/sh
# Selected SHA1 source claims in original order. The independent
# export_identity_inventory archive containing these records has SHA-256
# b9524dd195e19d88da27d2101924e84e4d9962a2d072631198e9a964956f3ab4.
set -eu
derive=$1
mode=${2:-full}
case "$mode" in
    --v169) coverage=archive-coverage-v169 ;;
    full) coverage=archive-coverage-v171 ;;
    *) echo "usage: $0 DERIVE [--v169]" >&2; exit 2 ;;
esac
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-word-array.XXXXXXXX")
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


gzip -dc "$here/maintainer/word-array/claims.gz" > "$work/claims"
pin=047ee75dbc2cc376e45df237525a76ac6db90319ab0f54917c6ad366113d9250
test "$(digest "$work/claims")" = "$pin"
check 3 archive-coverage-v167 "$work/claims" "$pin"
grep -q '^total 15 .* open 15$' "$work/out"
methods() {
    grep -q ' bounded_remainder 1 word_array_result 1 byte_array_result 1 byte_array_step 1 byte_array_exit 1 block_array_case 5 ' "$work/out"
    grep -q ' schedule_array_result 1 round_array_result 1 round_array_step 1 round_array_exit 1 ' "$work/out"
}
positive() {
    check 3 archive-coverage-v169 "$1" "$(digest "$1")"
    grep -q '^total 15 .* open 1$' "$work/out"
    grep -q '^open .*#s10.assert.1$' "$work/out"
    methods
    if [ "$mode" = full ]; then
        check 0 "$coverage" "$1" "$(digest "$1")"
        grep -q '^total 15 .* block_prefix_example 1 .*open 0$' "$work/out"
        methods
    fi
}
positive "$work/claims"

# Use unrelated package names, declarations, fields and SSA binders.
rename='s/m_sha1/m_other/g;s/sf_expand/sf_growth/g;s/sf_rounds/sf_apply/g;s/sf_rotl/sf_turn/g;s/sf_load_words/sf_read/g;s/x0_words/x0_source/g;s/b3_words/b3_old/g;s/b4_a/b4_first/g;s/b10_mix/b10_addend/g;s/b11_next/b11_out/g;s/T_Sha1/T_Context/g;s/f_block/f_buffer/g;s/f_bytes/f_total/g;s/f_state/f_words/g;s/sf_absorb/sf_insert/g;s/sf_output_byte/sf_digit/g;s/sf_finished/sf_answer/g;s/sf_compressed/sf_mix/g;s/sf_appended/sf_extend/g;s/sf_encoded/sf_dump/g;s/sf_final_words/sf_last/g;s/sf_zeroed/sf_reset/g;s/sf_with_length/sf_tail/g;s/x0_ctx/x0_receiver/g;s/x0_initial/x0_start/g;s/x0_bytes/x0_count/g;s/t0_0/t9_9/g;s/x1_i/x1_cursor/g;s/x1_state/x1_words/g;s/x0_data/x0_chunk/g;s/x0_n/x0_count/g;s/b3_prev/b3_old/g;s/b4_used/b4_cursor/g;s/b5_block/b5_changed/g;s/b6_state/b6_words/g'
tr '\000' '\037' < "$work/claims" | sed "$rename;s/sha1::/other::/g" | tr '\037' '\000' > "$work/renamed"
positive "$work/renamed"

# Unpack only this fixed fixture. It has no unit separator, and no
# trailing LF in a statement. Check byte identity before any edits.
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
pack() {
    printf '%s\000%s\000' "$(cat "$work/key$1")" "$(cat "$2")"
}
cat "$work/defs" > "$work/packed"
printf '\000' >> "$work/packed"
i=1
while [ "$i" -le 15 ]; do
    pack "$i" "$work/$i" >> "$work/packed"
    i=$((i+1))
done
cmp "$work/packed" "$work/claims"

# Keep each original ID and replace a premise, operation, return
# value or assertion in each statement. Recompute the archive pin.
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate() {
    sed "$2" "$work/$1" > "$work/edit"
    if [ "$(cat "$work/edit")" = "$(cat "$work/$1")" ]; then exit 1; fi
    pack "$1" "$work/edit" >> "$work/changed"
}
mutate 1 '4s/4294967295/4294967294/g'
mutate 2 '5s/5 : Int/6 : Int/g'
mutate 3 '5s/f_bytes := x0_ctx.f_bytes/f_bytes := (18446744073709551616 : Int)/'
mutate 4 '4s/18446744073709551616/18446744073709551617/g'
mutate 5 '3s/4294967295/4294967294/g'
mutate 6 '3s/20 : Int/19 : Int/g'
mutate 7 '27s/x0_i/x0_used/'
mutate 8 '52s/64 : Int/63 : Int/'
mutate 9 '40s/x0_next_bytes/x0_used/'
mutate 10 '84s/x1_digest/x0_digest/'
mutate 11 '36s/false/true/'
mutate 12 '95s/3395469782/3395469781/'
mutate 13 '103s/x3_state/x0_state/'
mutate 14 '6s/8 : Int/7 : Int/'
# Replace the reference with the actual digest of the literal input
# (independent shasum -a 1 over the 24 input bytes). Equality makes
# the asserted disequality false.
mutate 15 '6s/\[.*\]/[(132 : Int), (114 : Int), (237 : Int), (127 : Int), (101 : Int), (117 : Int), (147 : Int), (198 : Int), (131 : Int), (65 : Int), (151 : Int), (205 : Int), (143 : Int), (13 : Int), (200 : Int), (107 : Int), (88 : Int), (66 : Int), (194 : Int), (221 : Int)]/'
check 3 "$coverage" "$work/changed" "$(digest "$work/changed")"
grep -q '^total 15 .* open 15$' "$work/out"
check 1 "$coverage" "$work/changed" "$pin"

# Keep individual claims unchanged but alter a definition they need.
change_definition() {
    sed "$2" "$work/defs" > "$work/edit"
    if cmp -s "$work/edit" "$work/defs"; then exit 1; fi
    printf '\000' >> "$work/edit"
    pack "$1" "$work/$1" >> "$work/edit"
    check 3 "$coverage" "$work/edit" "$(digest "$work/edit")"
    grep -q '^total 1 .* open 1$' "$work/out"
}
change_definition 1 '24s/14 : Int/13 : Int/'
change_definition 2 '16s/(32 : Nat)/(64 : Nat)/'
change_definition 3 '46s/1 : Int/2 : Int/'
change_definition 4 '34s/4294967296/4294967297/'
change_definition 5 '34s/ % / + /'
change_definition 6 '67s/256 : Int/257 : Int/'
change_definition 7 '8s/f_state/f_extra/'
change_definition 8 '46s/63 : Int/62 : Int/'
change_definition 9 '51s/18446744073709551616/18446744073709551615/'
change_definition 10 '70s/1 : Int/2 : Int/'
change_definition 11 '64s/56 : Int/55 : Int/'
change_definition 12 '29s/b9_i < (40/b9_i < (41/'
change_definition 13 '34s/(3 : Int)/(2 : Int)/'
if [ "$mode" = full ]; then
    change_definition 15 '37s/1732584193/1732584194/'
    change_definition 15 '19s/16777216/16777217/'
    change_definition 15 '29s/1859775393/1859775394/'
    change_definition 15 '59s/256 : Int/255 : Int/'
fi
echo "Word arrays, guarded block updates and digest comparisons checked with $coverage."

