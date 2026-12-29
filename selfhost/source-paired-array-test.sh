#!/bin/sh
# Selected HMAC source claims in original order. The independent
# export_identity_inventory archive containing these records has SHA-256
# ef05d39eb069af0da8f72975a758e0215da4b3c259e801630be6e4841beb94be.
set -eu
derive=$1
coverage=archive-coverage-v185
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-paired-array.XXXXXXXX")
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


gzip -dc "$here/maintainer/paired-array/claims.gz" > "$work/claims"
pin=baf9270728c9377c29ebcfed8b6dc6497c205d007e122a212ac8b3cf16643776
test "$(digest "$work/claims")" = "$pin"
check 3 archive-coverage-v183 "$work/claims" "$pin"
grep -q '^total 34 .* open 34$' "$work/out"
positive() {
    check 0 "$coverage" "$1" "$(digest "$1")"
    grep -q '^total 34 .* open 0$' "$work/out"
    grep -q ' paired_result 3 paired_bounds 8 paired_pad_loop 8 ' "$work/out"
    grep -q ' paired_count 10 paired_exit 3 paired_empty 2 ' "$work/out"
}
positive "$work/claims"

# Use unrelated package names, declarations, fields and SSA binders.
rename='s/m_hmac/m_paired/g;s/m_sha1/m_narrow/g;s/m_sha512/m_wide/g;s/sf_finished/sf_done/g;s/sf_initial/sf_seed/g;s/sf_rotl/sf_turn_left/g;s/sf_rotr/sf_turn_right/g;s/sf_encoded/sf_bytes/g;s/sf_output_byte/sf_part/g;s/sf_final_words/sf_tail/g;s/sf_compressed/sf_combine/g;s/sf_expand/sf_schedule/g;s/sf_load_words/sf_load/g;s/sf_rounds/sf_steps/g;s/sf_padded/sf_masked/g;s/sf_key_byte/sf_element/g;s/sf_block_digest/sf_counted/g;s/sf_keyed_mac/sf_direct/g;s/sf_mac/sf_result/g;s/sf_absorbed/sf_size/g;s/sf_byte_count/sf_len/g;s/sf_message_limit/sf_limit/g;s/sf_appended/sf_changed/g;s/T_HmacSha/T_Pair/g;s/T_Sha1/T_Receiver/g;s/T_Hasher/T_Words/g;s/T_Algorithm/T_Mode/g;s/v_Sha512/v_Large/g;s/f_algorithm/f_version/g;s/f_block/f_buffer/g;s/f_bytes/f_measure/g;s/f_state/f_chain/g;s/f_inner/f_first/g;s/f_outer_pad/f_second/g;s/f_low/f_lo/g;s/f_high/f_hi/g;s/x0_digest/x0_computed/g;s/x0_key/x0_material/g;s/x0_ctx/x0_wrapper/g;s/b12_choose/b12_mixed/g;s/b13_majority/b13_bits/g;s/t0_0/t9_9/g'
tr '\000' '\037' < "$work/claims" | sed "$rename;s/hmac_sha/renamed_/g" | tr '\037' '\000' > "$work/renamed"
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
while [ "$i" -le 34 ]; do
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
mutate 1 '3s/255 : Int/0 : Int/'
mutate 2 '5s/255 : Int/0 : Int/'
mutate 3 '5s/255 : Int/0 : Int/'
mutate 4 '3s/255 : Int/0 : Int/'
mutate 5 '3s/255 : Int/0 : Int/'
mutate 6 '5s/255 : Int/0 : Int/'
mutate 7 '5s/255 : Int/0 : Int/'
mutate 8 '3s/255 : Int/0 : Int/'
mutate 9 '4s/218 : Int/219 : Int/'
mutate 10 '17s/0 : Int/1 : Int/'
mutate 11 '19s/0 : Int/1 : Int/'
mutate 12 '40s/54 : Int/55 : Int/'
mutate 13 '47s/92 : Int/93 : Int/'
mutate 14 '44s/64 : Int/65 : Int/'
mutate 15 '5s/2305843009213693951/0/'
mutate 16 '9s/ + / - /'
mutate 17 '4s/2305843009213693951/0/'
mutate 18 '8s/64 : Int/65 : Int/'
mutate 19 '8s/64 : Int/65 : Int/'
mutate 20 '14s/64 : Int/2305843009213693951 : Int/'
mutate 21 '14s/64 : Int/2305843009213693951 : Int/'
mutate 22 '14s/64 : Int/2305843009213693951 : Int/'
mutate 23 '14s/64 : Int/2305843009213693951 : Int/'
mutate 24 '36s/1 : Int/0 : Int/'
mutate 25 '3s/207 : Int/206 : Int/'
mutate 26 '26s/0 : Int/1 : Int/'
mutate 27 '28s/0 : Int/1 : Int/'
mutate 28 '49s/54 : Int/55 : Int/'
mutate 29 '56s/92 : Int/93 : Int/'
mutate 30 '53s/54 : Int/55 : Int/'
mutate 31 '53s/92 : Int/93 : Int/'
mutate 32 '24s/t3_0/x0_inner/'
mutate 33 '12s/x0_ctx.f_outer_pad/x0_message/'
mutate 34 '34s/1 : Int/0 : Int/'
check 3 "$coverage" "$work/changed" "$(digest "$work/changed")"
grep -q '^total 34 .* open 34$' "$work/out"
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
change_definition 1 '119s/20 : Int/19 : Int/'
change_definition 4 '111s/256 : Int/257 : Int/'
change_definition 5 '243s/64 : Int/63 : Int/'
change_definition 8 '235s/256 : Int/257 : Int/'
change_definition 9 '60s/4294967296/4294967297/'
change_definition 9 '73s/1859775393/1859775394/'
change_definition 9 '81s/1732584193/1732584194/'
change_definition 9 '108s/128 : Int/127 : Int/'
change_definition 9 '266s/64 : Int/65 : Int/'
change_definition 10 '272s/64 : Nat/63 : Nat/'
change_definition 13 '272s/bxor/bor/'
change_definition 14 '84s/f_bytes/f_extra/'
change_definition 15 '87s/2305843009213693951/2305843009213693952/'
change_definition 16 '283s/f_inner/f_outer_pad/'
change_definition 17 '84s/f_bytes/f_extra/'
change_definition 20 '87s/2305843009213693951/71/'
change_definition 24 '277s/92 : Int/91 : Int/'
change_definition 24 '280s/f_inner/f_extra/'
change_definition 25 '181s/4294967296/4294967297/'
change_definition 25 '184s/256 : Int/257 : Int/'
change_definition 25 '189s/61 : Int/60 : Int/'
change_definition 25 '194s/4794697086780616226/4794697086780616227/'
change_definition 25 '194s/b13_majority/b12_choose/g'
change_definition 25 '199s/80 : Int/79 : Int/'
change_definition 25 '208s/7640891576956012808/7640891576956012809/'
change_definition 25 '222s/128 : Int/127 : Int/'
change_definition 25 '227s/120 : Int/119 : Int/'
change_definition 25 '232s/112 : Int/111 : Int/'
change_definition 25 '235s/256 : Int/255 : Int/'
change_definition 25 '238s/64 : Nat/63 : Nat/'
change_definition 25 '243s/64 : Int/63 : Int/'
change_definition 25 '286s/128 : Int/129 : Int/'
change_definition 26 '292s/128 : Nat/127 : Nat/'
change_definition 29 '292s/bxor/bor/'
change_definition 32 '300s/f_inner/f_extra/'
change_definition 33 '297s/54 : Int/55 : Int/'
change_definition 34 '297s/92 : Int/93 : Int/'
change_definition 34 '300s/f_outer_pad/f_extra/'

# Also exercise the shared helper through its earlier profile. The
# last word-array claim asserts a disequality. Switching the expected
# value to the independently calculated digest makes that claim false.
gzip -dc "$here/maintainer/word-array/claims.gz" > "$work/word"
test "$(digest "$work/word")" = 047ee75dbc2cc376e45df237525a76ac6db90319ab0f54917c6ad366113d9250
tr '\000' '\037' < "$work/word" | awk -v dir="$work" '
    BEGIN { RS = "\037" }
    NR == 1 { printf "%s", $0 > (dir "/old-defs") }
    NR == 30 { printf "%s", $0 > (dir "/keyold") }
    NR == 31 { printf "%s", $0 > (dir "/old") }
'
older() {
    cat "$work/old-defs" > "$work/prefix"
    printf '\000' >> "$work/prefix"
    pack old "$1" >> "$work/prefix"
    check "$2" archive-coverage-v171 "$work/prefix" "$(digest "$work/prefix")"
    check "$2" "$coverage" "$work/prefix" "$(digest "$work/prefix")"
}
older "$work/old" 0
grep -q ' block_prefix_example 1 ' "$work/out"
sed '6s/\[.*\]/[(132 : Int), (114 : Int), (237 : Int), (127 : Int), (101 : Int), (117 : Int), (147 : Int), (198 : Int), (131 : Int), (65 : Int), (151 : Int), (205 : Int), (143 : Int), (13 : Int), (200 : Int), (107 : Int), (88 : Int), (66 : Int), (194 : Int), (221 : Int)]/' "$work/old" > "$work/edit"
older "$work/edit" 3
sed '2s/\[.*\]/[]/;3s/24 : Int/0 : Int/g' "$work/old" > "$work/edit"
older "$work/edit" 3
echo "Paired updates, length checks and fixed digest examples checked with $coverage."

