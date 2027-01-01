#!/bin/sh
# Compare std::fixed_width and its integer pair contracts against
# source inventories independently observed on the bootstrap compiler.
set -eu
export LC_ALL=C
derive=$1
driver=$2
test "$#" = 3
standard=$3
fixtures=$(dirname "$0")/maintainer/integer-ranges
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-integer-ranges.XXXXXXXX")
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
printf '%s\n' 'use std::fixed_width::bounds;' 'fn main() {}' > "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$work/lock"
"$driver" locked "$pkg" "$work/lock" > "$work/input"
seed=4d17279034dad058ee82db20c2dcc3664548f14c10efc21eab31a0339d149d98
source=78b0952ac791a93d708c0cc5a49ec41360ee6a68fca898304f7aa211ed7efdc5
archive=02babe668fce276f5c66e9fefedf6202e6002c0903aea07573fb1529479a9f78
printf 'makoto-seed/1 sha256:%s\n' "$seed" > "$work/expected"
cmp "$work/lock" "$work/expected"
test "$(digest < "$work/input")" = "$source"
printf 'makoto-source-payload/2 sha256:%s sha256:%s sha256:%s 52\n' "$seed" "$source" "$archive" > "$work/expected"
check() {
    "$derive" source-payload-candidate-v2 "$1" > "$work/pin"
    cmp "$work/pin" "$work/expected"
    "$derive" issue-payload-v2 "$1" "$work/pin" > "$work/evidence"
    "$derive" source-payload-v2 "$1" "$work/pin" "$work/evidence" > "$work/verified"
    grep -Fx "$2 declared source payload proofs independently replayed." "$work/verified" > /dev/null
}
check "$pkg" 52
cp "$work/evidence" "$work/imported"
sed '$d' "$work/evidence" > "$work/short"
reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/short"

test "$(grep -c '"method":1309}' "$work/evidence")" = 1
"$derive" evidence-lock-v1 payload-v2 "$work/pin" > "$work/extracted"
cmp "$work/lock" "$work/extracted"
reject 1 evidence-lock-v1 payload "$work/pin"
sed 's|payload/2 |payload/1 |' "$work/pin" > "$work/v1"
reject 1 evidence-lock-v1 payload-v2 "$work/v1"
reject 3 source-payload-candidate-v1 "$pkg"
grep -Fx 'Cannot establish __std_fixed_width::bounds#s25.postcondition.1' "$work/diagnostic" > /dev/null
reject 3 issue-payload-v1 "$pkg" "$work/v1"
reject 1 issue-payload-v2 "$pkg" "$work/v1"
reject 1 source-payload-v1 "$pkg" "$work/pin" "$work/evidence"
reject 1 source-payload-v2 "$pkg" "$work/v1" "$work/evidence"

# Even an exact v1 binding supplied with a canonical receipt must
# leave the integer pair postcondition open in that revision.
old=sha256:$( { printf 'makoto.payload-selection.v1\000'; cat "$work/v1"; } | digest)
awk -F'"' -v old="$old" 'BEGIN { OFS=FS } { $4=old; $16="makoto-payload-selection/1"; print }' \
    "$work/evidence" > "$work/old"
reject 1 source-payload-v1 "$pkg" "$work/v1" "$work/old"
grep -Fx 'Cannot replay __std_fixed_width::bounds#s25.postcondition.1' "$work/diagnostic" > /dev/null
sed 's/"method":1309}/"method":1}/' "$work/evidence" > "$work/other"
sed 's/"method":1309}/"method":01309}/' "$work/evidence" > "$work/padded"
sed 's/"method":1309}/"method":65535}/' "$work/evidence" > "$work/unknown"
sed 's/selection\/2/selection\/1/' "$work/evidence" > "$work/previous"
sed '2s/"method":[0-9]*}/"method":1309}/' "$work/evidence" > "$work/wrong_goal"
cat "$work/evidence" "$work/evidence" > "$work/extra"
sed 's/"method":1309}/"method":5}/' "$work/evidence" > "$work/unreduced"
sed 's/"method":1309}/"method":2}/' "$work/evidence" > "$work/binder"
for bad in other padded unknown previous wrong_goal extra unreduced binder; do
    reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/$bad"
done
for mode in 1307 1308 1309 1310 1311; do
    grep -F "\"method\":$mode}" "$work/evidence" > /dev/null
    sed "s/\"method\":$mode}/\"method\":1306}/" "$work/evidence" > "$work/mutated"
    reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/mutated"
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
    printf '%s\n' 'mod fixed_width;' 'fn main() {}' > "$dir/src/main.mkt"
    sed "$2" "$standard/fixed_width.mkt" > "$dir/src/fixed_width.mkt"
    sed "$3" "$standard/fixed_width.spec.mkt" > "$dir/src/fixed_width.spec.mkt"
    if test "$1" != baseline && cmp -s "$standard/fixed_width.mkt" "$dir/src/fixed_width.mkt" &&
        cmp -s "$standard/fixed_width.spec.mkt" "$dir/src/fixed_width.spec.mkt"; then
        echo "Unchanged $1" >&2
        exit 1
    fi
}
refuse() {
    variant "$@"
    reject 1 source-payload-candidate-v2 "$dir"
}
variant baseline '' ''
variant binding '' 's/pair]/slice]/g;s/Some(pair)/Some(slice)/;s/pair\[/slice[/g'
variant spelling '' 's/340282366920938463463374607431768211455/340282366920938463463374607431768211455BigInt/g'
variant flag 's/wrapping/truncate/g' 's/wrapping/truncate/g'
variant local 's/top/upper/g;s/low/lower/g' ''
variant helper 's/bounds/limits/g' 's/bounds/limits/g'
variant positive '' '/bounds(8,true)/s/\[-128,127\]/[128,127]/'
variant negative '' '/bounds(8,false)/s/\[0,255\]/[0,-255]/'
variant polarity '' '/bounds(129,true)/s/forbids/admits/'
variant zero '' 's/bounds(1,true)/bounds(0,true)/'
variant upper 's/width > 128/width > 129/' ''
variant swapped 's/\[low,top-1\]/[low,top-2]/' ''
variant guarded '' 's/wrapping ||/signed ||/'
variant alias '' 's/|| n == value/|| n != value/'
refuse machine '' 's/340282366920938463463374607431768211455/340282366920938463463374607431768211455u128/'
refuse unary '' 's/\[-128,127\]/[-128,+127]/'
refuse malformed '' 's/\[-128,127\]/[--128,127]/'
refuse extra_item '' 's/\[-128,127\]/[-128,127,0]/'
refuse missing '' 's/\[-128,127\]/[-128]/'
refuse signed '' 's/\[-128,127\]/[-128i64,127]/'
refuse wrong_type '' 's/Option<\[BigInt;2\]>/Option<[BigUint;2]>/'
refuse wrong_operand 's/value \&/unknown \&/' ''
refuse wrong_helper 's/let range = bounds/let range = unknown/' ''
refuse wrong_length 's/\[BigInt;2\]/[BigInt;3]/' 's/\[BigInt;2\]/[BigInt;3]/'
refuse mixed 's/0BigInt/0u32/' ''
refuse missing_call 's/signed)?/signed)/' ''
refuse wrong_index 's/range\[0\]/range[mask]/' ''
refuse wrong_result 's/\[low,top-1\]/[low,top-1,low]/' ''
refuse bad_shift 's/one << width/one << 1u64/' ''
refuse bad_mask 's/value \& (range/value | (range/' ''
refuse unknown_binder '' 's/Some(pair) =>/Some(x) =>/'

# Replace all changed statement hashes and the package binding in the
# original evidence. The proof method must fail on the changed proposition.
verified=0
refused=0
while read -r name status key log input archive count; do
    dir=$work/cases/$name
    test "$count" = 52
    printf 'makoto-source-payload/2 %s %s %s %s\n' "$log" "$input" "$archive" "$count" > "$work/expected"
    if test "$status" = 0; then
        check "$dir" 52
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
        # The original nonnegative domain method fails before the postcondition.
        if test "$name" = negative; then key=fixed_width::@example4#d.example.1; fi
        grep -Fx "Cannot replay $key" "$work/diagnostic" > /dev/null
        refused=$((refused+1))
    fi
done < "$fixtures/pins"
test "$verified" = 6
test "$refused" = 8
echo 'Replayed 52 imported claims and 52 claims in each of six explicit packages. Rejected eight false claims and 17 unsupported inputs.'
