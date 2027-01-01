#!/bin/sh
# Compare std::big_endian and mutable byte slice proposals with
# source inventories independently observed on the bootstrap compiler.
set -eu
export LC_ALL=C
derive=$1
driver=$2
test "$#" = 3
standard=$3
fixtures=$(dirname "$0")/maintainer/byte-slices
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-byte-slices.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
digest() {
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum)
    else
        hash=$(shasum -a 256)
    fi
    printf '%s\n' "${hash%% *}"
}
reject() {
    expected=$1
    shift
    rc=0
    "$derive" "$@" > "$work/out" 2> "$work/diagnostic" || rc=$?
    if test "$rc" != "$expected" || test -s "$work/out"; then
        echo "Unexpected status or output for $1 ($rc)" >&2
        cat "$work/diagnostic" >&2
        exit 1
    fi
}
pkg=$work/pkg
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'TOML'
[package]
name = "probe"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
io = true
fs = true
env = true
net = true
alloc = true
time = true
rand = true
thread = true
TOML
# The package resolver and receipt checker each receive a real import.
printf '%s\n' 'use std::big_endian::load_uint;' 'fn main() {}' > "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$work/lock"
"$driver" locked "$pkg" "$work/lock" > "$work/input"
seed=7181a3cac2a3376a796883fe1cd4699f389317609ea1a4f44191df45853cd677
source=8ece765e25e746b2679a91bfa03c045fd3b688bf3b3aa5403b16bae47333b053
archive=fcb2c0c06efbbe7cb61967dee48d2c0bf0ac13cd2d14139b7f1174859afe4298
printf 'makoto-seed/1 sha256:%s\n' "$seed" > "$work/expected"
cmp "$work/lock" "$work/expected"
test "$(digest < "$work/input")" = "$source"
printf 'makoto-source-payload/2 sha256:%s sha256:%s sha256:%s 59\n' "$seed" "$source" "$archive" > "$work/expected"
check() {
    "$derive" source-payload-candidate-v2 "$1" > "$work/pin"
    cmp "$work/pin" "$work/expected"
    "$derive" issue-payload-v2 "$1" "$work/pin" > "$work/evidence"
    "$derive" source-payload-v2 "$1" "$work/pin" "$work/evidence" > "$work/verified"
    grep -Fx '59 declared source payload proofs independently replayed.' "$work/verified" > /dev/null
}
check "$pkg"
cp "$work/evidence" "$work/imported"
sed '$d' "$work/evidence" > "$work/short"
reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/short"

test "$(grep -c '"method":1230}' "$work/evidence")" = 1
test "$(grep -c '"method":1229}' "$work/evidence")" = 4
test "$(grep -c '"method":1231}' "$work/evidence")" = 5
"$derive" evidence-lock-v1 payload-v2 "$work/pin" > "$work/extracted"
cmp "$work/lock" "$work/extracted"
reject 1 evidence-lock-v1 payload "$work/pin"
sed 's|payload/2 |payload/1 |' "$work/pin" > "$work/v1"
reject 1 evidence-lock-v1 payload-v2 "$work/v1"
reject 3 source-payload-candidate-v1 "$pkg"
grep -Fx 'Cannot establish __std_big_endian::load_uint#s32.overflow.1' "$work/diagnostic" > /dev/null
reject 3 issue-payload-v1 "$pkg" "$work/v1"
reject 1 issue-payload-v2 "$pkg" "$work/v1"
reject 1 source-payload-v1 "$pkg" "$work/pin" "$work/evidence"
reject 1 source-payload-v2 "$pkg" "$work/v1" "$work/evidence"

# Even an exact v1 binding supplied with a canonical receipt must
# leave the first widened byte bound open in that revision.
old=sha256:$( { printf 'makoto.payload-selection.v1\000'; cat "$work/v1"; } | digest)
awk -F'"' -v old="$old" 'BEGIN { OFS=FS } { $4=old; $16="makoto-payload-selection/1"; print }' \
    "$work/evidence" > "$work/old"
reject 1 source-payload-v1 "$pkg" "$work/v1" "$work/old"
grep -Fx 'Cannot replay __std_big_endian::load_uint#s32.overflow.1' "$work/diagnostic" > /dev/null
sed 's/"method":1230}/"method":1}/' "$work/evidence" > "$work/other"
sed 's/"method":1230}/"method":01230}/' "$work/evidence" > "$work/padded"
sed 's/"method":1230}/"method":65535}/' "$work/evidence" > "$work/unknown"
sed 's/selection\/2/selection\/1/' "$work/evidence" > "$work/previous"
sed '1s/"method":[0-9]*}/"method":1230}/' "$work/evidence" > "$work/wrong_goal"
cat "$work/evidence" "$work/evidence" > "$work/extra"
sed 's/"method":1229}/"method":1224}/' "$work/evidence" > "$work/none"
sed 's/"method":1231}/"method":1224}/' "$work/evidence" > "$work/model"
for bad in other padded unknown previous wrong_goal extra none model; do
    reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/$bad"
done
for action in build build-checked; do
    "$derive" source-payload-v2 "$pkg" "$work/pin" "$work/evidence" "--$action" > "$work/verified.c"
    "$driver" "$action-locked" "$pkg" "$work/lock" > "$work/direct.c"
    test -s "$work/verified.c"
    cmp "$work/direct.c" "$work/verified.c"
    reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/other" "--$action"
    reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/short" "--$action"
done

# Explicit companion files let each mutation keep its own S0 identity.
variant() {
    dir=$work/$1
    mkdir -p "$dir/src"
    cp "$pkg/Kamotsu.toml" "$dir/"
    tag=load_uint
    printf '%s\n' 'mod big_endian;' "use big_endian::$tag;" 'fn main() {}' > "$dir/src/main.mkt"
    sed "$2" "$standard/big_endian.mkt" > "$dir/src/big_endian.mkt"
    sed "$3" "$standard/big_endian.spec.mkt" > "$dir/src/big_endian.spec.mkt"
    if test "$1" != baseline && cmp -s "$standard/big_endian.mkt" "$dir/src/big_endian.mkt" &&
        cmp -s "$standard/big_endian.spec.mkt" "$dir/src/big_endian.spec.mkt"; then
        echo "No mutation for $1" >&2
        exit 1
    fi
}
refuse() {
    variant "$@"
    reject 1 source-payload-candidate-v2 "$dir"
}
variant baseline '' ''
variant hex_byte '' 's/255u8;16/0xffu8;16/g'
variant count '' 's/0u8;17/0u8;18/g'
variant rename 's/data/bytes/g' 's/data/bytes/g'
variant variable 's/start/offset/g' 's/start/offset/g'
variant shift_literal 's/n >> 8/n >> 0x8/' ''
variant shift 's/n >> 8/n >> 128/' ''
variant oversized 's/n % 256/n % 257/' ''
variant bad_divisor 's/n % 256/n % 0/' ''
variant wrong_offset '' 's/1, 2) admits None/1, 1) admits None/'
variant wrong_none '' 's/\[\], 0, 0) admits None/[], 0, 0) admits Some(0)/'
variant wrong_state '' 's/\[1\] => \[1\], 0, 0, 2/[1] => [2], 0, 0, 2/'
refuse large_byte '' 's/255u8;16/256u8;16/g'
refuse wrong_kind '' 's/255u8;16/255u64;16/g'
refuse typed_count '' 's/255u8;16/255u8;16u32/g'
refuse expression '' 's/255u8;16/255u8;15+1/g'
refuse unknown_count '' 's/255u8;16/255u8;width/g'
refuse extra_item '' 's/255u8;16/255u8;16,0/g'
refuse wrong_old '' 's/old(data)/old(start)/'
refuse old_unbound '' 's/old(data)/old(other)/'
refuse missing_state '' 's/\[0u8;16\] => \[255u8;16\]/[0u8;16]/'
refuse wrong_width '' 's/== old(data)@/== old(data)@ + 1/'
refuse unrecognized '' 's/old(data)/new(data)/'
refuse owner '' 's/data@ == old/width@ == old/'
refuse extra_state '' 's/old(data)@/old(data)@@/'
refuse wrong_target 's/\[u8\]/[u64]/g' ''

# Replace all changed statement hashes and the package binding in the
# original evidence. The proof method must fail on the changed proposition.
verified=0
refused=0
while read -r name status key log input archive count; do
    dir=$work/$name
    test "$count" = 59
    printf 'makoto-source-payload/2 %s %s %s %s\n' "$log" "$input" "$archive" "$count" > "$work/expected"
    if test "$status" = 0; then
        check "$dir"
        if test "$name" = baseline; then
            cp "$work/evidence" "$work/original"
            reject 1 source-payload-v2 "$dir" "$work/pin" "$work/imported"
        else
            reject 1 source-payload-v2 "$dir" "$work/pin" "$work/original"
        fi
        verified=$((verified+1))
    else
        test "$status" = 3
        reject 3 source-payload-candidate-v2 "$dir"
        grep -Fx "Cannot establish $key" "$work/diagnostic" > /dev/null
        reject 3 issue-payload-v2 "$dir" "$work/expected"
        grep -Fx "Cannot establish $key" "$work/diagnostic" > /dev/null
        base=sha256:$( { printf 'makoto.payload-selection.v2\000'; cat "$work/expected"; } | digest)
        awk -F'"' -v name="$name" -v base="$base" '
            BEGIN { OFS = FS }
            NR == FNR {
                split($0, row, " ")
                if (row[1] == name) changed[row[2]] = row[3]
                next
            }
            {
                $4 = base
                if ($12 in changed) $8 = changed[$12]
                print
            }
        ' "$fixtures/changes" "$work/original" > "$work/rebound"
        if test "$name" = wrong_none; then
            # The new Some payload also changes its domain proof. First
            # check rejection of the stale None method, then repair that
            # proof so the checker reaches the false example itself.
            reject 1 source-payload-v2 "$dir" "$work/expected" "$work/rebound"
            grep -Fx "Cannot replay big_endian::@example8#d.example.1" "$work/diagnostic" > /dev/null
            sed '/@example8#d.example.1/s/"method":3}/"method":1224}/' "$work/rebound" > "$work/updated"
            mv "$work/updated" "$work/rebound"
        fi
        reject 1 source-payload-v2 "$dir" "$work/expected" "$work/rebound"
        grep -Fx "Cannot replay $key" "$work/diagnostic" > /dev/null
        refused=$((refused+1))
    fi
done < "$fixtures/pins"
test "$verified" = 6
test "$refused" = 6
echo 'std::big_endian and 6 explicit packages replayed 59 claims each. Six false goals and 14 unsupported inputs were rejected.'
