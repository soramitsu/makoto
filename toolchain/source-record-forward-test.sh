#!/bin/sh
# Compare std::partial_bits record constructors and projections with
# source inventories independently observed on the bootstrap compiler.
set -eu
export LC_ALL=C
derive=$1
driver=$2
test "$#" = 3
standard=$3
fixtures=$(dirname "$0")/maintainer/record-forward
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-record-forward.XXXXXXXX")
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
printf '%s\n' 'use std::partial_bits::Word;' 'fn main() {}' > "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$work/lock"
"$driver" locked "$pkg" "$work/lock" > "$work/input"
seed=c4aafb8c09e7044d51d065e0aad5069b9af5c6cefa5a5dd6d1c2a59d2faec9e8
source=8772f588abb48c5b99e94e7bbddc942e25eba02400cb82fd70b8b95211388f10
archive=44012a99ea14449ee90c396a175dafbd5886ff16b77fa128a3ceb62af819bef7
printf 'makoto-seed/1 sha256:%s\n' "$seed" > "$work/expected"
cmp "$work/lock" "$work/expected"
test "$(digest < "$work/input")" = "$source"
printf 'makoto-source-payload/2 sha256:%s sha256:%s sha256:%s 152\n' "$seed" "$source" "$archive" > "$work/expected"
check() {
    "$derive" source-payload-candidate-v2 "$1" > "$work/pin"
    cmp "$work/pin" "$work/expected"
    "$derive" issue-payload-v2 "$1" "$work/pin" > "$work/evidence"
    "$derive" source-payload-v2 "$1" "$work/pin" "$work/evidence" > "$work/verified"
    grep -Fx '152 declared source payload proofs independently replayed.' "$work/verified" > /dev/null
}
check "$pkg"
cp "$work/evidence" "$work/imported"
sed '$d' "$work/evidence" > "$work/short"
reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/short"

test "$(grep -c '"method":1283}' "$work/evidence")" = 1
"$derive" evidence-lock-v1 payload-v2 "$work/pin" > "$work/extracted"
cmp "$work/lock" "$work/extracted"
reject 1 evidence-lock-v1 payload "$work/pin"
sed 's|payload/2 |payload/1 |' "$work/pin" > "$work/v1"
reject 1 evidence-lock-v1 payload-v2 "$work/v1"
reject 3 source-payload-candidate-v1 "$pkg"
grep -Fx 'Cannot establish __std_partial_bits::rotate_right#s32.postcondition.1' "$work/diagnostic" > /dev/null
reject 3 issue-payload-v1 "$pkg" "$work/v1"
reject 1 issue-payload-v2 "$pkg" "$work/v1"
reject 1 source-payload-v1 "$pkg" "$work/pin" "$work/evidence"
reject 1 source-payload-v2 "$pkg" "$work/v1" "$work/evidence"

# Even an exact v1 binding supplied with a canonical receipt must
# leave the record field proof open in that revision.
old=sha256:$( { printf 'makoto.payload-selection.v1\000'; cat "$work/v1"; } | digest)
awk -F'"' -v old="$old" 'BEGIN { OFS=FS } { $4=old; $16="makoto-payload-selection/1"; print }' \
    "$work/evidence" > "$work/old"
reject 1 source-payload-v1 "$pkg" "$work/v1" "$work/old"
grep -Fx 'Cannot replay __std_partial_bits::rotate_right#s32.postcondition.1' "$work/diagnostic" > /dev/null
sed 's/"method":1283}/"method":1}/' "$work/evidence" > "$work/other"
sed 's/"method":1283}/"method":01283}/' "$work/evidence" > "$work/padded"
sed 's/"method":1283}/"method":65535}/' "$work/evidence" > "$work/unknown"
sed 's/selection\/2/selection\/1/' "$work/evidence" > "$work/previous"
sed '2s/"method":[0-9]*}/"method":1283}/' "$work/evidence" > "$work/wrong_goal"
cat "$work/evidence" "$work/evidence" > "$work/extra"
sed 's/"method":1283}/"method":5}/' "$work/evidence" > "$work/unreduced"
sed 's/"method":1283}/"method":2}/' "$work/evidence" > "$work/binder"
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
    tag=Word
    printf '%s\n' 'mod partial_bits;' "use partial_bits::$tag;" 'fn main() {}' > "$dir/src/main.mkt"
    sed "$2" "$standard/partial_bits.mkt" > "$dir/src/partial_bits.mkt"
    sed "$3" "$standard/partial_bits.spec.mkt" > "$dir/src/partial_bits.spec.mkt"
    if test "$1" != baseline && cmp -s "$standard/partial_bits.mkt" "$dir/src/partial_bits.mkt" &&
        cmp -s "$standard/partial_bits.spec.mkt" "$dir/src/partial_bits.spec.mkt"; then
        echo "No mutation for $1" >&2
        exit 1
    fi
}
refuse() {
    variant "$@"
    reject 1 source-payload-candidate-v2 "$dir"
}
variant baseline '' ''
variant local 's/lower/bottom/g' ''
variant binder 's/upper/top/g' ''
variant field 's/unknown/unset/g' 's/unknown/unset/g'
variant spelling '' 's/ones:u64::MAX/ones:18446744073709551615u64/g'
variant rename '' 's/Some(w)/Some(r)/g;s/w\./r\./g'
variant rotate '' '/^pub fn rotate_right/{ n;s/w.width == a.width/w.width == 1/; }'
variant smaller '' '/^pub fn rotate_right/{ n;s/w.width <= 64/w.width <= 63/; }'
variant wrong_width '' '/^example word(0,1,1)/s/width:1/width:2/'
variant polarity '' '/^example word(8,0,4)/s/width:3/width:4/'
variant max_value '' '/^example concrete(Word {ones:u64::MAX/s/Some(u64::MAX)/Some(1)/'
variant resize '' '/^example resize(Word {ones:2,unknown:1,width:2},64)/s/width:64/width:63/'
refuse wrong_word '' 's/ones:u64::MAX/ones:usize::MAX/'
refuse wrong_width_type '' 's/width:64/width:u64::MAX/'
refuse wrong_small '' 's/ones:u64::MAX/ones:u32::MAX/'
refuse index_value '' 's/ones:u64::MAX/ones:1usize/'
refuse word_value '' 's/width:64/width:64u64/'
refuse missing '' 's/ones:u64::MAX,//'
refuse extra '' 's/ones:u64::MAX/ones:0,ones:u64::MAX/'
refuse wrong_field '' 's/ones:u64::MAX/zero:u64::MAX/'
refuse negative '' 's/ones:u64::MAX/ones:-1/'
refuse broken '' 's/ones:u64::MAX/ones:u64::/'
refuse stale 's/ones:ones/ones:missing/' ''
refuse reordered 's/ones:ones, unknown:unknown/unknown:unknown, ones:ones/' ''
refuse mixed 's/ones:ones/ones:true/' ''
refuse short 's/ones:ones, //' ''
refuse longer 's/ones:ones/ones:ones, ones:ones/' ''

# Replace all changed statement hashes and the package binding in the
# original evidence. The proof method must fail on the changed proposition.
verified=0
refused=0
while read -r name status key log input archive count; do
    dir=$work/cases/$name
    test "$count" = 152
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
echo 'std::partial_bits and 6 explicit packages replayed 152 claims each. Six false goals and 15 unsupported inputs were rejected.'
