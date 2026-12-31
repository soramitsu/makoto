#!/bin/sh
# Compare std::cartesian and optional index vectors with
# source inventories independently observed on the bootstrap compiler.
set -eu
export LC_ALL=C
derive=$1
driver=$2
test "$#" = 3
standard=$3
fixtures=$(dirname "$0")/maintainer/index-vectors
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-index-vectors.XXXXXXXX")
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
printf '%s\n' 'use std::cartesian::size;' 'fn main() {}' > "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$work/lock"
"$driver" locked "$pkg" "$work/lock" > "$work/input"
seed=c7dd5c7e1952b1f54473b287976d3d6a5b62ddd268a0869107e788e681e91e44
source=e29cfe825703104df1f378c48cc5ac467a0b72129150b629ff5eec26e1377fe4
archive=7b8d5ca8d991d72689ef357cdd63fe3f3d9a59758dd8c86835ffcba8ed1d1168
printf 'makoto-seed/1 sha256:%s\n' "$seed" > "$work/expected"
cmp "$work/lock" "$work/expected"
test "$(digest < "$work/input")" = "$source"
printf 'makoto-source-payload/2 sha256:%s sha256:%s sha256:%s 56\n' "$seed" "$source" "$archive" > "$work/expected"
check() {
    "$derive" source-payload-candidate-v2 "$1" > "$work/pin"
    cmp "$work/pin" "$work/expected"
    "$derive" issue-payload-v2 "$1" "$work/pin" > "$work/evidence"
    "$derive" source-payload-v2 "$1" "$work/pin" "$work/evidence" > "$work/verified"
    grep -Fx '56 declared source payload proofs independently replayed.' "$work/verified" > /dev/null
}
check "$pkg"
cp "$work/evidence" "$work/imported"
sed '$d' "$work/evidence" > "$work/short"
reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/short"

test "$(grep -c '"method":1240}' "$work/evidence")" = 1
test "$(grep -c '"method":1239}' "$work/evidence")" = 13
test "$(grep -c '"method":1241}' "$work/evidence")" = 2
"$derive" evidence-lock-v1 payload-v2 "$work/pin" > "$work/extracted"
cmp "$work/lock" "$work/extracted"
reject 1 evidence-lock-v1 payload "$work/pin"
sed 's|payload/2 |payload/1 |' "$work/pin" > "$work/v1"
reject 1 evidence-lock-v1 payload-v2 "$work/v1"
reject 3 source-payload-candidate-v1 "$pkg"
grep -Fx 'Cannot establish __std_cartesian::size#s4.postcondition.1' "$work/diagnostic" > /dev/null
reject 3 issue-payload-v1 "$pkg" "$work/v1"
reject 1 issue-payload-v2 "$pkg" "$work/v1"
reject 1 source-payload-v1 "$pkg" "$work/pin" "$work/evidence"
reject 1 source-payload-v2 "$pkg" "$work/v1" "$work/evidence"

# Even an exact v1 binding supplied with a canonical receipt must
# leave the first guarded Some proposal open in that revision.
old=sha256:$( { printf 'makoto.payload-selection.v1\000'; cat "$work/v1"; } | digest)
awk -F'"' -v old="$old" 'BEGIN { OFS=FS } { $4=old; $16="makoto-payload-selection/1"; print }' \
    "$work/evidence" > "$work/old"
reject 1 source-payload-v1 "$pkg" "$work/v1" "$work/old"
grep -Fx 'Cannot replay __std_cartesian::size#s4.postcondition.1' "$work/diagnostic" > /dev/null
sed 's/"method":1240}/"method":1}/' "$work/evidence" > "$work/other"
sed 's/"method":1240}/"method":01240}/' "$work/evidence" > "$work/padded"
sed 's/"method":1240}/"method":65535}/' "$work/evidence" > "$work/unknown"
sed 's/selection\/2/selection\/1/' "$work/evidence" > "$work/previous"
sed '2s/"method":[0-9]*}/"method":1240}/' "$work/evidence" > "$work/wrong_goal"
cat "$work/evidence" "$work/evidence" > "$work/extra"
sed 's/"method":1239}/"method":5}/' "$work/evidence" > "$work/unreduced"
sed 's/"method":1241}/"method":2}/' "$work/evidence" > "$work/binder"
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
    tag=size
    printf '%s\n' 'mod cartesian;' "use cartesian::$tag;" 'fn main() {}' > "$dir/src/main.mkt"
    sed "$2" "$standard/cartesian.mkt" > "$dir/src/cartesian.mkt"
    sed "$3" "$standard/cartesian.spec.mkt" > "$dir/src/cartesian.spec.mkt"
    if test "$1" != baseline && cmp -s "$standard/cartesian.mkt" "$dir/src/cartesian.mkt" &&
        cmp -s "$standard/cartesian.spec.mkt" "$dir/src/cartesian.spec.mkt"; then
        echo "No mutation for $1" >&2
        exit 1
    fi
}
refuse() {
    variant "$@"
    reject 1 source-payload-candidate-v2 "$dir"
}
variant baseline '' ''
variant alias 's/widths/radices/g' 's/widths/radices/g'
variant local 's/out/digits/g' ''
variant capture '' 's/Some(v)/Some(items)/g;s/v ==/items ==/g;s/v.len/items.len/g'
variant typed '' 's/Some(\[1,1\])/Some([1usize,1usize])/'
variant maximum '' 's/Some(\[1,1\])/Some([usize::MAX,1])/'
variant return 's/return Some(1)/return Some(2)/' ''
variant entry 's/invariant p <= widths/invariant p < widths/' ''
variant preservation 's/invariant p <= widths/invariant p == widths/' ''
variant empty '' 's/size(\[\]) admits Some(1)/size([]) admits Some(2)/'
variant wrong_length '' 's/Some(\[1,1\])/Some([1])/'
variant wrong_none '' 's/coordinates(\[\],1) admits None/coordinates([],1) forbids None/'
variant polarity '' 's/forbids Some(\[1\])/forbids Some([1,1])/'
refuse bad_value '' 's/Some(\[1,1\])/Some([1u64,1])/'
refuse bad_maximum '' 's/Some(\[1,1\])/Some([u64::MAX,1])/'
refuse oversized '' 's/Some(\[1,1\])/Some([18446744073709551616,1])/'
refuse negative '' 's/Some(\[1,1\])/Some([-1,1])/'
refuse expression '' 's/Some(\[1,1\])/Some([0+1,1])/'
refuse repetition '' 's/Some(\[1,1\])/Some([1;2])/'
refuse missing '' 's/Some(\[1,1\])/Some()/'
refuse surplus '' 's/Some(\[1,1\])/Some([1,1],0)/'
refuse wrong_width '' 's/size(\[2,3,4\])/size([2u64,3,4])/'
refuse wrong_alias '' 's/size(\[2,3,4\])/size([u64::MAX,3,4])/'
refuse extra '' 's/size(\[2,3,4\])/size([2,3,4],0)/'
refuse wrong_collection '' 's/Option<Vec<usize>>/Option<Vec<u64>>/'
refuse bad_capture '' 's/v.len()/other.len()/'
refuse wrong_vector 's/out: Vec<usize>/out: Vec<u64>/' ''
refuse malformed_body 's/Some(out)/Some(widths)/' ''

# Replace all changed statement hashes and the package binding in the
# original evidence. The proof method must fail on the changed proposition.
verified=0
refused=0
while read -r name status key log input archive count; do
    dir=$work/cases/$name
    test "$count" = 56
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
test "$refused" = 7
echo 'std::cartesian and 6 explicit packages replayed 56 claims each. Seven false goals and 15 unsupported inputs were rejected.'
