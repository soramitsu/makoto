#!/bin/sh
# Selected SM3 source claims in original order. The independent
# export_identity_inventory archive containing these records has SHA-256
# 214e80d769f13cdfe279e092ef15f680f84882494575663829c08168d081bf48.
set -eu
derive=$1
coverage=archive-coverage-v175
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-segment-array.XXXXXXXX")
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


gzip -dc "$here/maintainer/segment-array/claims.gz" > "$work/claims"
pin=29c2ac1009450835dcde36de8ce5cb76b1531bfc198433b1d24b789d81136d6a
test "$(digest "$work/claims")" = "$pin"
check 3 archive-coverage-v173 "$work/claims" "$pin"
grep -q '^total 18 .* open 18$' "$work/out"
positive() {
    check 0 "$coverage" "$1" "$(digest "$1")"
    grep -q '^total 18 .* masked_word_case 2 xor_array_result 2 segment_array_result 2 segment_array_trace 3 ' "$work/out"
    grep -q ' masked_array_exit 1 segment_digest 2 segment_flags 1 span_schedule_result 1 ' "$work/out"
    grep -q ' lane_array_result 1 lane_array_step 1 lane_array_exit 1 segment_example 1 .*open 0$' "$work/out"
}
positive "$work/claims"

# Use unrelated package names, declarations, fields and SSA binders.
rename='s/m_sm3/m_other/g;s/sf_expand/sf_growth/g;s/sf_rounds/sf_apply/g;s/sf_rotl/sf_turn/g;s/sf_load_words/sf_read/g;s/x0_words/x0_source/g;s/b3_words/b3_old/g;s/b4_a/b4_first/g;s/b16_ff/b16_addend/g;s/b19_tt2/b19_out/g;s/T_Sm3/T_Context/g;s/f_block/f_buffer/g;s/f_bytes/f_total/g;s/f_state/f_words/g;s/sf_absorb/sf_insert/g;s/sf_output_byte/sf_digit/g;s/sf_finished/sf_answer/g;s/sf_compressed/sf_mix/g;s/sf_appended/sf_extend/g;s/sf_encoded/sf_dump/g;s/sf_final_words/sf_last/g;s/sf_zeroed/sf_reset/g;s/sf_with_length/sf_tail/g;s/x0_ctx/x0_receiver/g;s/x0_initial/x0_start/g;s/x0_bytes/x0_count/g;s/t0_0/t9_9/g;s/x1_i/x1_cursor/g;s/x1_state/x1_words/g;s/x0_data/x0_chunk/g;s/x0_n/x0_count/g;s/b4_prev/b4_old/g;s/b5_used/b5_cursor/g;s/b6_block/b6_changed/g;s/b7_state/b7_words/g;s/sf_rotated_t/sf_number/g'
tr '\000' '\037' < "$work/claims" | sed "$rename;s/sm3::/other::/g" | tr '\037' '\000' > "$work/renamed"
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
while [ "$i" -le 18 ]; do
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
mutate 1 '3s/4294967295/10/'
mutate 2 '4s/4294967295/0/g'
mutate 3 '5s/4294967295/0/g'
mutate 4 '5s/18446744073709551615/0/'
mutate 5 '5s/18446744073709551615/0/'
mutate 6 '3s/4294967295/0/'
mutate 7 '3s/255 : Int/0 : Int/'
mutate 8 '48s/0 : Int/1 : Int/'
mutate 9 '88s/x2_state/x1_state/'
mutate 10 '68s/x3_ctx/x0_ctx/'
mutate 11 '62s/x1_digest/x0_digest/'
mutate 12 '17s/true/false/'
mutate 13 '21s/1937774191/1937774190/'
mutate 14 '6s/2043430169/2043430168/'
mutate 15 '148s/bxor/bor/'
mutate 16 '81s/x0_state t101_0/x0_state (1 : Int)/'
mutate 17 '38s/x0_bad = true/x0_bad = false/'
mutate 18 '39s/102 : Int/103 : Int/'
check 3 "$coverage" "$work/changed" "$(digest "$work/changed")"
grep -q '^total 18 .* open 18$' "$work/out"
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
change_definition 1 '16s/(32 : Nat)/(64 : Nat)/'
change_definition 2 '22s/16777216/16777217/'
change_definition 3 '32s/((4294967295 : Int) -/((4294967295 : Int) +/'
change_definition 4 '40s/63 : Int/62 : Int/'
change_definition 5 '40s/63 : Int/62 : Int/'
change_definition 6 '37s/(32 : Nat)/(64 : Nat)/'
change_definition 7 '61s/256 : Int/257 : Int/'
change_definition 8 '8s/f_state/f_extra/'
change_definition 9 '40s/63 : Int/62 : Int/'
change_definition 10 '45s/18446744073709551616/18446744073709551615/'
change_definition 11 '58s/56 : Int/55 : Int/'
change_definition 12 '10s/f_bytes/f_extra/'
change_definition 13 '9s/f_block/f_extra/'
change_definition 14 '19s/2043430169/2043430168/'
change_definition 15 '32s/b12_i < (16/b12_i < (17/'
change_definition 16 '37s/(7 : Int)/(6 : Int)/'
change_definition 17 '8s/f_state/f_extra/'
change_definition 18 '22s/16777216/16777217/'
change_definition 18 '27s/(23 : Int)/(22 : Int)/'
change_definition 18 '32s/b12_i < (16/b12_i < (17/'
change_definition 18 '37s/(7 : Int)/(6 : Int)/'
change_definition 18 '40s/63 : Int/62 : Int/'
change_definition 18 '45s/18446744073709551616/18446744073709551615/'
change_definition 18 '48s/(0 : Int)))/(-1 : Int)))/'
change_definition 18 '53s/256 : Int/255 : Int/'
change_definition 18 '58s/128 : Int/127 : Int/'
change_definition 18 '61s/256 : Int/257 : Int/'
change_definition 18 '64s/(32 : Int)/(31 : Int)/'
change_definition 18 '69s/(32 : Int)/(31 : Int)/'

# An unrelated input and output, computed independently using
# printf xyz | openssl dgst -sm3
alternative() {
    sed "$1" "$work/18" > "$work/edit"
    cat "$work/defs" > "$work/example"
    printf '\000' >> "$work/example"
    pack 18 "$work/edit" >> "$work/example"
    check "$2" "$coverage" "$work/example" "$(digest "$work/example")"
}
edit='2s/97 : Int/120 : Int/;2s/98 : Int/121 : Int/;2s/99 : Int/122 : Int/'
alternative "$edit" 3
alternative '5s/1937774191/1937774190/' 3
alternative '20s/x1_state/x0_state/' 3
alternative '29s/x2_state/x0_state/' 3
alternative "$edit;"'39s/\[.*\]/[(134 : Int), (159 : Int), (255 : Int), (68 : Int), (7 : Int), (36 : Int), (1 : Int), (74 : Int), (126 : Int), (8 : Int), (108 : Int), (139 : Int), (54 : Int), (128 : Int), (244 : Int), (207 : Int), (198 : Int), (163 : Int), (57 : Int), (6 : Int), (112 : Int), (246 : Int), (231 : Int), (117 : Int), (90 : Int), (79 : Int), (12 : Int), (67 : Int), (193 : Int), (195 : Int), (29 : Int), (182 : Int)]/' 0
grep -q '^total 1 .* segment_example 1 .*open 0$' "$work/out"
echo "Segment appends, eight-lane updates and digest examples checked with $coverage."

