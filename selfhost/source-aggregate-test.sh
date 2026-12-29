#!/bin/sh
# The 17 open GHASH and POLYVAL statements in the S0 export with digest
# 01913205a9f8007a20b8b65e9849bbfde16b00251712e2e8a56f8e4f1c63abb0.
# Each rejected variant carries a freshly computed archive digest.
set -eu
derive=$1
coverage=archive-coverage-v183
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-aggregate.XXXXXXXX")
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
gzip -dc "$here/maintainer/aggregate/claims.gz" > "$work/claims"
pin=ad0a5af0171ea4f9bcc4e15b269a1934b544ef7b8a1cc0ba8de77cb394c2b363
test "$(digest "$work/claims")" = "$pin"
check 3 archive-coverage-v181 "$work/claims" "$pin"
grep -q '^total 17 .* open 17$' "$work/out"
positive() {
    check 0 "$coverage" "$1" "$(digest "$1")"
    grep -q '^total 17 .* aggregate_equal 6 aggregate_fields 6 aggregate_constructor 1 aggregate_vector 3 aggregate_difference 1 open 0$' "$work/out"
}
positive "$work/claims"
tr '\000' '\037' < "$work/claims" | sed 's/polyval/first/g;s/ghash/second/g;s/sf_same_key/sf_aligned/g;s/sf_value/sf_contents/g;s/sf_le_bytes/sf_emit/g;s/sf_le_half/sf_decode/g;s/f_inner/f_box/g;s/f_key_high/f_primary/g;s/f_key_low/f_secondary/g;s/x0_state/x0_accumulator/g;s/x0_block/x0_input/g' | tr '\037' '\000' > "$work/renamed"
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
while [ "$i" -le 17 ]; do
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
mutate 1 '$s/255 : Int/254 : Int/g'
mutate 2 '$s/f_low := x0_low/f_low := (18446744073709551616 : Int)/g'
mutate 3 '$s/(15 : Int)/(16 : Int)/g'
mutate 4 '$s/(16 : Int)/(17 : Int)/g'
mutate 5 's/f_low := (0 : Int)/f_low := (1 : Int)/'
mutate 6 's/with f_low :=/with f_key_low :=/'
mutate 7 's/sf_same_key cw31_0 x1_state/sf_same_key cw31_0 cw31_0/'
mutate 8 's/h8 : t2_0 = cr2/h8 : False → t2_0 = cr2/'
mutate 9 '$s/13979173243358019584/13979173243358019585/'
mutate 10 '34s/65536/65537/'
mutate 11 '10s/65536/65537/'
mutate 12 's/h13 : MakotoPkg/h13 : False → MakotoPkg/'
mutate 13 's/sf_same_key cw2_0 x0_state.f_inner/sf_same_key cw2_0 cw2_0/'
mutate 14 's/sf_same_key x1_state x0_state/sf_same_key x1_state x1_state/'
mutate 15 's/h9 : t1_0 = cr2/h9 : t1_0 = cr0/'
mutate 16 '3s/15 : Int/14 : Int/'
mutate 17 's/128 : Int/0 : Int/g'
check 3 "$coverage" "$work/changed" "$(digest "$work/changed")"
grep -q '^total 17 .* open 17$' "$work/out"

# An altered definition must invalidate its dependent evidence.
declaration() {
    sed "$2" "$work/defs" > "$work/altered"
    if cmp -s "$work/defs" "$work/altered"; then exit 1; fi
    printf '\000' >> "$work/altered"
    pack "$1" "$work/$1" >> "$work/altered"
    check 3 "$coverage" "$work/altered" "$(digest "$work/altered")"
    grep -Fxq "open $(cat "$work/key$1")" "$work/out"
}
declaration 1 '26s/256 : Int/257 : Int/'
declaration 4 '41s/15 : Int/16 : Int/'
declaration 5 '32s/0 : Int/1 : Int/'
declaration 6 '35s/f_key_low/f_low/g'
declaration 7 '35s/f_key_low/f_low/g'
declaration 8 '29s/f_low x0_p.f_high/f_high x0_p.f_low/'
declaration 10 '23s/65536/65537/'
declaration 11 '26s/65536/65537/'
declaration 13 '50s/sf_same_key/sf_other/'
declaration 15 '44s/sf_reverse16/sf_value/'
declaration 16 '41s/15 : Int/14 : Int/'
# Reducing this coefficient by one clears the first byte but leaves
# other bytes nonzero. Only full evaluation establishes this variant.
sed '23s/72057594037927936/72057594037927935/' "$work/defs" > "$work/altered"
printf '\000' >> "$work/altered"
pack 17 "$work/17" >> "$work/altered"
check 0 "$coverage" "$work/altered" "$(digest "$work/altered")"
grep -q '^total 1 .* evaluated 1 .* aggregate_difference 0 open 0$' "$work/out"
# Zeroing the final weight or returning sixteen zero bytes actually
# falsifies the conclusion, including the upper half of the result.
declaration 17 '23s/72057594037927936/0/'
declaration 17 '26s/x0_low/(0 : Int)/g;26s/x0_high/(0 : Int)/g'
echo 'Replayed 17 aggregate claims, renamed forms and a full evaluation. Refused 17 changed statements and 13 altered definitions.'
