#!/bin/sh
# Compare std::integer_vector and BigInt projections with
# source inventories independently observed on the bootstrap compiler.
set -eu
export LC_ALL=C
derive=$1
driver=$2
test "$#" = 3
standard=$3
fixtures=$(dirname "$0")/maintainer/integer-vectors
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-integer-vectors.XXXXXXXX")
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
printf '%s\n' 'use std::integer_vector::equal;' 'fn main() {}' > "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$work/lock"
"$driver" locked "$pkg" "$work/lock" > "$work/input"
seed=6b675ffccdbf3dc751330fbe2d5a3d9c0d463f8c2aad9f7a39eed3a735bd4a92
source=5ffe2fc96a246096fac6f4a0bbae3d772175853b7833dc905d9da2865f6c04cb
archive=7ca00b9b72c8cb84616176298c39104964513b9477689d818212f3c2c652592d
printf 'makoto-seed/1 sha256:%s\n' "$seed" > "$work/expected"
cmp "$work/lock" "$work/expected"
test "$(digest < "$work/input")" = "$source"
printf 'makoto-source-payload/2 sha256:%s sha256:%s sha256:%s 132\n' "$seed" "$source" "$archive" > "$work/expected"
check() {
    "$derive" source-payload-candidate-v2 "$1" > "$work/pin"
    cmp "$work/pin" "$work/expected"
    "$derive" issue-payload-v2 "$1" "$work/pin" > "$work/evidence"
    "$derive" source-payload-v2 "$1" "$work/pin" "$work/evidence" > "$work/verified"
    grep -Fx '132 declared source payload proofs independently replayed.' "$work/verified" > /dev/null
}
check "$pkg"
cp "$work/evidence" "$work/imported"
sed '$d' "$work/evidence" > "$work/short"
reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/short"

test "$(grep -c '"method":1287}' "$work/evidence")" = 1
"$derive" evidence-lock-v1 payload-v2 "$work/pin" > "$work/extracted"
cmp "$work/lock" "$work/extracted"
reject 1 evidence-lock-v1 payload "$work/pin"
sed 's|payload/2 |payload/1 |' "$work/pin" > "$work/v1"
reject 1 evidence-lock-v1 payload-v2 "$work/v1"
reject 3 source-payload-candidate-v1 "$pkg"
grep -Fx 'Cannot establish __std_integer_vector::complement_nonnegative#s23.postcondition.1' "$work/diagnostic" > /dev/null
reject 3 issue-payload-v1 "$pkg" "$work/v1"
reject 1 issue-payload-v2 "$pkg" "$work/v1"
reject 1 source-payload-v1 "$pkg" "$work/pin" "$work/evidence"
reject 1 source-payload-v2 "$pkg" "$work/v1" "$work/evidence"

# Even an exact v1 binding supplied with a canonical receipt must
# leave the sequence update proof open in that revision.
old=sha256:$( { printf 'makoto.payload-selection.v1\000'; cat "$work/v1"; } | digest)
awk -F'"' -v old="$old" 'BEGIN { OFS=FS } { $4=old; $16="makoto-payload-selection/1"; print }' \
    "$work/evidence" > "$work/old"
reject 1 source-payload-v1 "$pkg" "$work/v1" "$work/old"
grep -Fx 'Cannot replay __std_integer_vector::complement_nonnegative#s23.postcondition.1' "$work/diagnostic" > /dev/null
sed 's/"method":1287}/"method":1}/' "$work/evidence" > "$work/other"
sed 's/"method":1287}/"method":01287}/' "$work/evidence" > "$work/padded"
sed 's/"method":1287}/"method":65535}/' "$work/evidence" > "$work/unknown"
sed 's/selection\/2/selection\/1/' "$work/evidence" > "$work/previous"
sed '2s/"method":[0-9]*}/"method":1287}/' "$work/evidence" > "$work/wrong_goal"
cat "$work/evidence" "$work/evidence" > "$work/extra"
sed 's/"method":1287}/"method":5}/' "$work/evidence" > "$work/unreduced"
sed 's/"method":1287}/"method":2}/' "$work/evidence" > "$work/binder"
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
    tag=equal
    printf '%s\n' 'mod integer_vector;' "use integer_vector::$tag;" 'fn main() {}' > "$dir/src/main.mkt"
    sed "$2" "$standard/integer_vector.mkt" > "$dir/src/integer_vector.mkt"
    sed "$3" "$standard/integer_vector.spec.mkt" > "$dir/src/integer_vector.spec.mkt"
    if test "$1" != baseline && cmp -s "$standard/integer_vector.mkt" "$dir/src/integer_vector.mkt" &&
        cmp -s "$standard/integer_vector.spec.mkt" "$dir/src/integer_vector.spec.mkt"; then
        echo "No mutation for $1" >&2
        exit 1
    fi
}
refuse() {
    variant "$@"
    reject 1 source-payload-candidate-v2 "$dir"
}
variant baseline '' ''
variant local 's/row/items/g' ''
variant lemma 's/dimension/count_entries/g' ''
variant field 's/divisor/divider/g' ''
variant spelling '' 's/18446744073709551616/18446744073709551616BigInt/g'
variant rename '' 's/row/output/g'
variant wrong_head 's/row\[0\] = -1 - a/row[0] = -2 - a/' ''
variant count '' 's/admits Some(\[0,2\])/admits Some([0])/'
variant polarity '' 's/forbids Some(\[8\])/admits Some([8])/'
variant wrong_width '' 's/Some(\[36893488147419103232\])/Some([])/'
variant larger '' 's/Some(\[-18446744073709551617,/Some([-18446744073709551618,/'
variant signed '' 's/forbids Some(\[0,-1\])/admits Some([0,-1])/'
refuse machine '' 's/18446744073709551616/18446744073709551616u64/g'
refuse unsigned '' 's/18446744073709551616/18446744073709551616BigUint/g'
refuse confusion '' 's/-3,0,2/-3usize,0,2/'
refuse missing '' 's/-3,0,2/-3,,2/'
refuse trailing '' 's/-3,0,2/-3,0,2,/'
refuse malformed '' 's/-3,0,2/--3,0,2/'
refuse wrong_type '' 's/Option<Vec<BigInt>>/Option<Vec<i32>>/'
refuse broken '' 's/Some(\[0,2\])/Some([0,false])/'
refuse out_of_range '' 's/18446744073709551616/18446744073709551616i128/g'
refuse stale 's/dimension(row@,n)/dimension(row@,missing)/' ''
refuse not_sequence 's/dimension(row@,n)/dimension(row,n)/' ''
refuse extra_lemma 's/^lemma dimension/lemma spare() ensures true {}\
lemma dimension/' ''
refuse wrong_view 's/Seq<BigInt>/Seq<u8>/' ''
refuse wrong_binder 's/n: BigInt)/n: u8)/' ''
refuse wrong_call 's/dimension(row@,n)/dimension(row@,i)/' ''

# Replace all changed statement hashes and the package binding in the
# original evidence. The proof method must fail on the changed proposition.
verified=0
refused=0
while read -r name status key log input archive count; do
    dir=$work/cases/$name
    test "$count" = 132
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
echo 'std::integer_vector and 6 explicit packages replayed 132 claims each. Six false goals and 15 unsupported inputs were rejected.'
