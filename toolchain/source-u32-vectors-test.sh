#!/bin/sh
# Compare std::utf8 scalar vectors and grouped option clauses with
# source inventories independently observed on the bootstrap compiler.
set -eu
export LC_ALL=C
derive=$1
driver=$2
test "$#" = 3
standard=$3
fixtures=$(dirname "$0")/maintainer/u32-vectors
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-u32-vectors.XXXXXXXX")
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
printf '%s\n' 'use std::utf8::valid;' 'fn main() {}' > "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$work/lock"
"$driver" locked "$pkg" "$work/lock" > "$work/input"
seed=5640b171e4269e69de2204f87a66ed5207a12635708ef8fb4dda9e216572ccff
source=7829211402c7f5345965f4323fdef7667272bd3f37716a67e810864c7f61ee6b
archive=c3e5f121956240ef6b85a0e5846437d11aef5a7e09bfa6cbc3e5aba3676608d5
printf 'makoto-seed/1 sha256:%s\n' "$seed" > "$work/expected"
cmp "$work/lock" "$work/expected"
test "$(digest < "$work/input")" = "$source"
printf 'makoto-source-payload/2 sha256:%s sha256:%s sha256:%s 105\n' "$seed" "$source" "$archive" > "$work/expected"
check() {
    "$derive" source-payload-candidate-v2 "$1" > "$work/pin"
    cmp "$work/pin" "$work/expected"
    "$derive" issue-payload-v2 "$1" "$work/pin" > "$work/evidence"
    "$derive" source-payload-v2 "$1" "$work/pin" "$work/evidence" > "$work/verified"
    grep -Fx '105 declared source payload proofs independently replayed.' "$work/verified" > /dev/null
}
check "$pkg"
cp "$work/evidence" "$work/imported"
sed '$d' "$work/evidence" > "$work/short"
reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/short"

test "$(grep -c '"method":1280}' "$work/evidence")" = 17
"$derive" evidence-lock-v1 payload-v2 "$work/pin" > "$work/extracted"
cmp "$work/lock" "$work/extracted"
reject 1 evidence-lock-v1 payload "$work/pin"
sed 's|payload/2 |payload/1 |' "$work/pin" > "$work/v1"
reject 1 evidence-lock-v1 payload-v2 "$work/v1"
reject 3 source-payload-candidate-v1 "$pkg"
grep -Fx 'Cannot establish __std_utf8::@example8#d.example.1' "$work/diagnostic" > /dev/null
reject 3 issue-payload-v1 "$pkg" "$work/v1"
reject 1 issue-payload-v2 "$pkg" "$work/v1"
reject 1 source-payload-v1 "$pkg" "$work/pin" "$work/evidence"
reject 1 source-payload-v2 "$pkg" "$work/v1" "$work/evidence"

# Even an exact v1 binding supplied with a canonical receipt must
# leave the first scalar vector domain open in that revision.
old=sha256:$( { printf 'makoto.payload-selection.v1\000'; cat "$work/v1"; } | digest)
awk -F'"' -v old="$old" 'BEGIN { OFS=FS } { $4=old; $16="makoto-payload-selection/1"; print }' \
    "$work/evidence" > "$work/old"
reject 1 source-payload-v1 "$pkg" "$work/v1" "$work/old"
grep -Fx 'Cannot replay __std_utf8::@example8#d.example.1' "$work/diagnostic" > /dev/null
sed 's/"method":1280}/"method":1}/' "$work/evidence" > "$work/other"
sed 's/"method":1280}/"method":01280}/' "$work/evidence" > "$work/padded"
sed 's/"method":1280}/"method":65535}/' "$work/evidence" > "$work/unknown"
sed 's/selection\/2/selection\/1/' "$work/evidence" > "$work/previous"
sed '2s/"method":[0-9]*}/"method":1280}/' "$work/evidence" > "$work/wrong_goal"
cat "$work/evidence" "$work/evidence" > "$work/extra"
sed 's/"method":1280}/"method":5}/' "$work/evidence" > "$work/unreduced"
sed 's/"method":1280}/"method":2}/' "$work/evidence" > "$work/binder"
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
    tag=valid
    printf '%s\n' 'mod utf8;' "use utf8::$tag;" 'fn main() {}' > "$dir/src/main.mkt"
    sed "$2" "$standard/utf8.mkt" > "$dir/src/utf8.mkt"
    sed "$3" "$standard/utf8.spec.mkt" > "$dir/src/utf8.spec.mkt"
    if test "$1" != baseline && cmp -s "$standard/utf8.mkt" "$dir/src/utf8.mkt" &&
        cmp -s "$standard/utf8.spec.mkt" "$dir/src/utf8.spec.mkt"; then
        echo "No mutation for $1" >&2
        exit 1
    fi
}
refuse() {
    variant "$@"
    reject 1 source-payload-candidate-v2 "$dir"
}
variant baseline '' ''
variant local 's/out/values/g' ''
variant capture '' 's/items/result_data/g'
variant condition 's/rest/remaining/g' ''
variant max '' 's/2048,55295/2048,u32::MAX/'
variant typed '' 's/65536,1114111/65536u32,1114111u32/'
variant too_many '' 's/admits Some(\[\])/admits Some([0])/'
variant long '' 's/65536,1114111/65536,1114111,0,1,2,3,4,5,6/'
variant empty '' 's/forbids Some(\[0\])/forbids Some([])/'
variant polarity '' 's/admits Some(\[2048/forbids Some([2048/'
variant invalid '' 's/valid(\[\]) == true/valid([]) == false/'
variant end_offset '' 's/prefix_end(\[\], 4) == Some(0)/prefix_end([], 4) == Some(1)/'
refuse duplicate '' 's/2048,55295/2048,,55295/'
refuse trailing '' 's/2048,55295/2048,55295,/'
refuse empty_item '' 's/2048,55295/,/'
refuse repeated '' 's/2048,55295/0;3/'
refuse expression '' 's/2048,55295/2048+1,55295/'
refuse wrong_type '' 's/2048,55295/2048usize,55295/'
refuse wrong_const '' 's/2048,55295/2048,u64::MAX/'
refuse wrong_field '' 's/2048,55295/2048,u32::BAD/'
refuse wide '' 's/2048,55295/4294967296,55295/'
refuse negative '' 's/2048,55295/-1,55295/'
refuse stale '' 's/items.len()/missing.len()/'
refuse wrong_result '' 's/Option<Vec<u32>>/Option<Vec<u16>>/'
refuse wrong_owner 's/let mut out: Vec<u32>/let mut out: Vec<u8>/' ''
refuse wrong_element 's/vec_push(\&mut out,value)/vec_push(\&mut out,rest)/' ''
refuse wrong_index 's/rest = if c < 224/rest = if missing < 224/' ''

# Replace all changed statement hashes and the package binding in the
# original evidence. The proof method must fail on the changed proposition.
verified=0
refused=0
while read -r name status key log input archive count; do
    dir=$work/cases/$name
    test "$count" = 105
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
echo 'std::utf8 and 6 explicit packages replayed 105 claims each. Six false goals and 15 unsupported inputs were rejected.'
