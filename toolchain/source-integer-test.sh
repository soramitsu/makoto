#!/bin/sh
# Compare std::integer magnitude, pair and mutable vector contracts against
# source inventories independently observed on the bootstrap compiler.
set -eu
export LC_ALL=C
derive=$1
driver=$2
test "$#" = 3
standard=$3
fixtures=$(dirname "$0")/maintainer/integer
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-integer.XXXXXXXX")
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
printf '%s\n' 'use std::integer::unsigned_abs_i128;' 'fn main() {}' > "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$work/lock"
"$driver" locked "$pkg" "$work/lock" > "$work/input"
seed=5d331021b62c8c60108d8f14660413b963f1bc4c7ab7038b6d430663a9da1fca
source=a495a4fe836efcd5a0b102173ca6080af80bc6d8e22afcc196e7d8274693c051
archive=d5d6ec970ae46236e14590c48b0924df2db73b2a45907a5e3ba92d4c8613ea2d
printf 'makoto-seed/1 sha256:%s\n' "$seed" > "$work/expected"
cmp "$work/lock" "$work/expected"
test "$(digest < "$work/input")" = "$source"
printf 'makoto-source-payload/2 sha256:%s sha256:%s sha256:%s 156\n' "$seed" "$source" "$archive" > "$work/expected"
check() {
    "$derive" source-payload-candidate-v2 "$1" > "$work/pin"
    cmp "$work/pin" "$work/expected"
    "$derive" issue-payload-v2 "$1" "$work/pin" > "$work/evidence"
    "$derive" source-payload-v2 "$1" "$work/pin" "$work/evidence" > "$work/verified"
    grep -Fx "$2 declared source payload proofs independently replayed." "$work/verified" > /dev/null
}
check "$pkg" 156
cp "$work/evidence" "$work/imported"
sed '$d' "$work/evidence" > "$work/short"
reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/short"

test "$(grep -c '"method":1325}' "$work/evidence")" = 1
"$derive" evidence-lock-v1 payload-v2 "$work/pin" > "$work/extracted"
cmp "$work/lock" "$work/extracted"
reject 1 evidence-lock-v1 payload "$work/pin"
sed 's|payload/2 |payload/1 |' "$work/pin" > "$work/v1"
reject 1 evidence-lock-v1 payload-v2 "$work/v1"
reject 3 source-payload-candidate-v1 "$pkg"
grep -Fx 'Cannot establish __std_integer::unsigned_abs_i128#s2.overflow.1' "$work/diagnostic" > /dev/null
reject 3 issue-payload-v1 "$pkg" "$work/v1"
reject 1 issue-payload-v2 "$pkg" "$work/v1"
reject 1 source-payload-v1 "$pkg" "$work/pin" "$work/evidence"
reject 1 source-payload-v2 "$pkg" "$work/v1" "$work/evidence"

# Even an exact v1 binding supplied with a canonical receipt must
# leave the first signed addition open in that revision.
old=sha256:$( { printf 'makoto.payload-selection.v1\000'; cat "$work/v1"; } | digest)
awk -F'"' -v old="$old" 'BEGIN { OFS=FS } { $4=old; $16="makoto-payload-selection/1"; print }' \
    "$work/evidence" > "$work/old"
reject 1 source-payload-v1 "$pkg" "$work/v1" "$work/old"
grep -Fx 'Cannot replay __std_integer::unsigned_abs_i128#s2.overflow.1' "$work/diagnostic" > /dev/null
sed 's/"method":1325}/"method":1}/' "$work/evidence" > "$work/other"
sed 's/"method":1325}/"method":01325}/' "$work/evidence" > "$work/padded"
sed 's/"method":1325}/"method":65535}/' "$work/evidence" > "$work/unknown"
sed 's/selection\/2/selection\/1/' "$work/evidence" > "$work/previous"
sed '2s/"method":[0-9]*}/"method":1325}/' "$work/evidence" > "$work/wrong_goal"
cat "$work/evidence" "$work/evidence" > "$work/extra"
sed 's/"method":1325}/"method":5}/' "$work/evidence" > "$work/unreduced"
sed 's/"method":1325}/"method":2}/' "$work/evidence" > "$work/binder"
for bad in other padded unknown previous wrong_goal extra unreduced binder; do
    reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/$bad"
done
for mode in 1317 1318 1319 1320 1321 1322 1323 1324 1325; do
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
    printf '%s\n' 'mod integer;' 'fn main() {}' > "$dir/src/main.mkt"
    sed "$2" "$standard/integer.mkt" > "$dir/src/integer.mkt"
    sed "$3" "$standard/integer.spec.mkt" > "$dir/src/integer.spec.mkt"
    if test "$1" != baseline && cmp -s "$standard/integer.mkt" "$dir/src/integer.mkt" &&
        cmp -s "$standard/integer.spec.mkt" "$dir/src/integer.spec.mkt"; then
        echo "Unchanged $1" >&2
        exit 1
    fi
}
refuse() {
    variant "$@"
    reject 1 source-payload-candidate-v2 "$dir"
}
variant baseline '' ''
variant variable 's/value/arg/g' 's/value/arg/g'
variant endpoints '' 's/unsigned_abs_i128(-1) == 1;/unsigned_abs_i128(-2) == 2;/'
variant insert '' 's/\[-1\], -1)/[-37], -37)/'
variant sequence 's/values/records/g' 's/values/records/g'
variant pair '' 's/floor_divmod(7,3) admits Some(\[2,1\]);/floor_divmod(22,5) admits Some([4,2]);/'
variant minimum '' 's/unsigned_abs_i128(i128::MIN) == 170141183460469231731687303715884105728;/unsigned_abs_i128(i128::MIN) == 170141183460469231731687303715884105727;/'
variant incorrect '' 's/unsigned_abs_i128(-18446744073709551617) == 18446744073709551617;/unsigned_abs_i128(-18446744073709551617) == 0;/'
variant negative '' 's/unsigned_abs_i128(-1) == 1;/unsigned_abs_i128(-1) != 1;/'
variant negate 's/return (-(value + 1)) as u128 + 1;/return (-(value + 1)) as u128 + 0;/' ''
variant grew '' 's/\[\] => \[-1\], -1)/[] => [-1, 2], -1)/'
variant shrank '' 's/\[-1, 3\] => \[-1, 2, 3\]/[-1, 3] => [-1]/'
variant not_allowed '' 's/\[1, 2\] => \[1\], 2) forbids/[1, 2] => [1, 2], 2) forbids/'
variant some_zero '' 's/floor_divmod(-7,3) admits Some/floor_divmod(-7,0) admits Some/'
variant none_nonzero '' 's/floor_divmod(-7,0) admits None/floor_divmod(-7,3) admits None/'
variant forbids_nonzero '' 's/floor_divmod(7,3) forbids None/floor_divmod(7,0) forbids None/'
refuse wrong_i128 '' 's/unsigned_abs_i128(-1) == 1;/unsigned_abs_i128(-1i64) == 1;/'
refuse wrong_u128 '' 's/unsigned_abs_i128(-1) == 1;/unsigned_abs_i128(-1) == 1u64;/'
refuse wrong_enum '' 's/unsigned_abs_i128(i128::MAX)/unsigned_abs_i128(u128::MAX)/'
refuse below_min '' 's/unsigned_abs_i128(-1)/unsigned_abs_i128(-170141183460469231731687303715884105729)/'
refuse above_max '' 's/unsigned_abs_i128(-1)/unsigned_abs_i128(170141183460469231731687303715884105728)/'
refuse unsigned_over '' 's/unsigned_abs_i128(-1) == 1;/unsigned_abs_i128(-1) == 340282366920938463463374607431768211456;/'
refuse unsigned_bad '' 's/unsigned_abs_i128(-1) == 1;/unsigned_abs_i128(-1) == -1;/'
refuse wrong_input 's/value: i128/value: i64/' ''
refuse wrong_cast 's/as u128/as u64/' ''
refuse wrong_abs '' 's/if value < 0/if value >= 0/'
refuse bad_pair '' 's/Some(\[2,1\])/Some([2])/'
refuse excess_pair '' 's/Some(\[2,1\])/Some([2, 1, 5])/'
refuse pair_type '' 's/Option<\[BigInt;2\]>/Option<[u64;2]>/'
refuse vector_type 's/Vec<BigInt>/Vec<u8>/' ''
refuse slice_type 's/\[BigInt\], at/[u64], at/' ''
refuse borrow_type 's/place(\&mut values/place(\&values/' ''
refuse wrong_push 's/vec_push(\&mut values, n)/vec_push(\&mut values, lo)/' ''
refuse wrong_write 's/values\[at\] = n;/values[at] = at;/' ''
refuse wrong_literal '' 's/\[-1\], -1)/[1usize], -1)/'
refuse wrong_lemma 's/push_length(values@, n)/push_length(values@, lo)/' ''

# Replace all changed statement hashes and the package binding in the
# original evidence. The proof method must fail on the changed proposition.
verified=0
refused=0
while read -r name status key log input archive count; do
    dir=$work/cases/$name
    test "$count" = 156
    printf 'makoto-source-payload/2 %s %s %s %s\n' "$log" "$input" "$archive" "$count" > "$work/expected"
    if test "$status" = 0; then
        check "$dir" 156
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
test "$refused" = 10
echo 'Replayed 156 imported claims and 156 claims in each of six explicit packages. Rejected ten false claims and 20 unsupported inputs.'
