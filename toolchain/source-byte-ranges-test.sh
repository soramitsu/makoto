#!/bin/sh
# Compare std::byte_ranges and widened word calculations with
# source inventories independently observed on the bootstrap compiler.
set -eu
export LC_ALL=C
derive=$1
driver=$2
test "$#" = 3
standard=$3
fixtures=$(dirname "$0")/maintainer/byte-ranges
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-byte-ranges.XXXXXXXX")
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
printf '%s\n' 'use std::byte_ranges::claim;' 'fn main() {}' > "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$work/lock"
"$driver" locked "$pkg" "$work/lock" > "$work/input"
seed=e11803bd37d48f87118033af8a6beda576935f3fc6311207bcebe1499676d6d3
source=3ff2061cf73fdcb08d9b65516c98c1bc7d6186f22958125047316d16ccc3f9d6
archive=e2809cf2c456e01c9beb89deb02002f42fd0a68c4222291c325b926688d10f7d
printf 'makoto-seed/1 sha256:%s\n' "$seed" > "$work/expected"
cmp "$work/lock" "$work/expected"
test "$(digest < "$work/input")" = "$source"
printf 'makoto-source-payload/2 sha256:%s sha256:%s sha256:%s 90\n' "$seed" "$source" "$archive" > "$work/expected"
check() {
    "$derive" source-payload-candidate-v2 "$1" > "$work/pin"
    cmp "$work/pin" "$work/expected"
    "$derive" issue-payload-v2 "$1" "$work/pin" > "$work/evidence"
    "$derive" source-payload-v2 "$1" "$work/pin" "$work/evidence" > "$work/verified"
    grep -Fx '90 declared source payload proofs independently replayed.' "$work/verified" > /dev/null
}
check "$pkg"
cp "$work/evidence" "$work/imported"
sed '$d' "$work/evidence" > "$work/short"
reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/short"

test "$(grep -c '"method":1232}' "$work/evidence")" = 1
test "$(grep -c '"method":1233}' "$work/evidence")" = 1
test "$(grep -c '"method":1234}' "$work/evidence")" = 1
"$derive" evidence-lock-v1 payload-v2 "$work/pin" > "$work/extracted"
cmp "$work/lock" "$work/extracted"
reject 1 evidence-lock-v1 payload "$work/pin"
sed 's|payload/2 |payload/1 |' "$work/pin" > "$work/v1"
reject 1 evidence-lock-v1 payload-v2 "$work/v1"
reject 3 source-payload-candidate-v1 "$pkg"
grep -Fx 'Cannot establish __std_byte_ranges::translate#s41.overflow.1' "$work/diagnostic" > /dev/null
reject 3 issue-payload-v1 "$pkg" "$work/v1"
reject 1 issue-payload-v2 "$pkg" "$work/v1"
reject 1 source-payload-v1 "$pkg" "$work/pin" "$work/evidence"
reject 1 source-payload-v2 "$pkg" "$work/v1" "$work/evidence"

# Even an exact v1 binding supplied with a canonical receipt must
# leave the first widened difference bound open in that revision.
old=sha256:$( { printf 'makoto.payload-selection.v1\000'; cat "$work/v1"; } | digest)
awk -F'"' -v old="$old" 'BEGIN { OFS=FS } { $4=old; $16="makoto-payload-selection/1"; print }' \
    "$work/evidence" > "$work/old"
reject 1 source-payload-v1 "$pkg" "$work/v1" "$work/old"
grep -Fx 'Cannot replay __std_byte_ranges::translate#s41.overflow.1' "$work/diagnostic" > /dev/null
sed 's/"method":1232}/"method":1}/' "$work/evidence" > "$work/other"
sed 's/"method":1232}/"method":01232}/' "$work/evidence" > "$work/padded"
sed 's/"method":1232}/"method":65535}/' "$work/evidence" > "$work/unknown"
sed 's/selection\/2/selection\/1/' "$work/evidence" > "$work/previous"
sed '1s/"method":[0-9]*}/"method":1232}/' "$work/evidence" > "$work/wrong_goal"
cat "$work/evidence" "$work/evidence" > "$work/extra"
sed 's/"method":1233}/"method":5}/' "$work/evidence" > "$work/unreduced"
sed 's/"method":1234}/"method":2}/' "$work/evidence" > "$work/binder"
for bad in other padded unknown previous wrong_goal extra unreduced binder; do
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
    dir=$work/cases/$1
    mkdir -p "$dir/src"
    cp "$pkg/Kamotsu.toml" "$dir/"
    tag=claim
    printf '%s\n' 'mod byte_ranges;' "use byte_ranges::$tag;" 'fn main() {}' > "$dir/src/main.mkt"
    sed "$2" "$standard/byte_ranges.mkt" > "$dir/src/byte_ranges.mkt"
    sed "$3" "$standard/byte_ranges.spec.mkt" > "$dir/src/byte_ranges.spec.mkt"
    if test "$1" != baseline && cmp -s "$standard/byte_ranges.mkt" "$dir/src/byte_ranges.mkt" &&
        cmp -s "$standard/byte_ranges.spec.mkt" "$dir/src/byte_ranges.spec.mkt"; then
        echo "No mutation for $1" >&2
        exit 1
    fi
}
refuse() {
    variant "$@"
    reject 1 source-payload-candidate-v2 "$dir"
}
variant baseline '' ''
variant bool_input '' 's/intersects(2,4,5,1)/intersects(2u64,4u64,5u64,1u64)/'
variant hex '' 's/intersects(2,4,5,1)/intersects(0x2,0x4,0x5,0x1)/'
variant rename 's/distance/gap/g' ''
variant result '' 's/Some(at)/Some(pos)/g;s/at +/pos +/g'
variant variable 's/start/index/g' 's/start/index/g'
variant difference 's/limit as u128-start/start-limit as u128/' ''
variant wrong_post '' 's/at + base == offset + address/at + base == offset + base/'
variant wrong_value '' 's/1,1) == Some(0)/1,1) == Some(1)/'
variant wrong_bool '' 's/intersects(2,4,5,1) == true/intersects(2,4,5,1) == false/'
variant polarity '' 's/2,0,1) != true/2,0,1) == true/'
variant bad_mark '' 's/2,1) forbids true/2,1) admits true/'
refuse bad_result '' 's/intersects(2,4,5,1) == true/intersects(2,4,5,1) == 1/'
refuse missing '' 's/intersects(2,4,5,1)/intersects(2,4,5)/'
refuse extra_item '' 's/intersects(2,4,5,1)/intersects(2,4,5,1,0)/'
refuse held '' 's/intersects(2,4,5,1)/intersects(2,4,5,1 => 2)/'
refuse wrong_kind '' 's/intersects(2,4,5,1)/intersects(2u32,4,5,1)/'
refuse too_wide '' 's/intersects(2,4,5,1)/intersects(18446744073709551616,4,5,1)/'
refuse other_alias '' 's/intersects(2,4,5,1)/intersects(usize::MAX,4,5,1)/'
refuse unknown '' 's/intersects(2,4,5,1)/intersects(x,4,5,1)/'
refuse mutated_op 's/limit as u128-start/limit as u128*start/' ''
refuse wrong_cast 's/start as usize/start as u64/' ''
refuse bad_compare 's/start > limit as u128/start < limit as u128/' ''
refuse missing_state '' 's/\[2,0,0,3\] => \[2,1,1,3\]/[2,0,0,3]/'
refuse old_unbound '' 's/old(used)/old(other)/'
refuse wrong_target '' 's/at + base/unbound + base/'

# Replace all changed statement hashes and the package binding in the
# original evidence. The proof method must fail on the changed proposition.
verified=0
refused=0
while read -r name status key log input archive count; do
    dir=$work/cases/$name
    test "$count" = 90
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
        reject 1 source-payload-v2 "$dir" "$work/expected" "$work/rebound"
        grep -Fx "Cannot replay $key" "$work/diagnostic" > /dev/null
        refused=$((refused+1))
    fi
done < "$fixtures/pins"
test "$verified" = 6
test "$refused" = 6
echo 'std::byte_ranges and 6 explicit packages replayed 90 claims each. Six false goals and 14 unsupported inputs were rejected.'
