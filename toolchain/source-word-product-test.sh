#!/bin/sh
# Compare std::xorshift64 and closed wrapping products with
# source inventories independently observed on the bootstrap compiler.
set -eu
export LC_ALL=C
derive=$1
driver=$2
test "$#" = 3
standard=$3
fixtures=$(dirname "$0")/maintainer/word-product
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-word-product.XXXXXXXX")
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
printf '%s\n' 'use std::xorshift64::draw;' 'fn main() {}' > "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$work/lock"
"$driver" locked "$pkg" "$work/lock" > "$work/input"
seed=afde17f95461719e19584121b9bfcc672ac0c0beba9b9e8b29092d35d422744c
source=014bb43ab83d2d6ef01e599d9f0e05b8a827c8cf95ee106edf7ced945d4d368d
archive=516d562643b8f6b7c105b6be157d32728473d0e45afda7059971abd3c639e935
printf 'makoto-seed/1 sha256:%s\n' "$seed" > "$work/expected"
cmp "$work/lock" "$work/expected"
test "$(digest < "$work/input")" = "$source"
printf 'makoto-source-payload/2 sha256:%s sha256:%s sha256:%s 25\n' "$seed" "$source" "$archive" > "$work/expected"
check() {
    "$derive" source-payload-candidate-v2 "$1" > "$work/pin"
    cmp "$work/pin" "$work/expected"
    "$derive" issue-payload-v2 "$1" "$work/pin" > "$work/evidence"
    "$derive" source-payload-v2 "$1" "$work/pin" "$work/evidence" > "$work/verified"
    grep -Fx '25 declared source payload proofs independently replayed.' "$work/verified" > /dev/null
}
check "$pkg"
cp "$work/evidence" "$work/imported"
sed '$d' "$work/evidence" > "$work/short"
reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/short"

test "$(grep -c '"method":1227}' "$work/evidence")" = 8
"$derive" evidence-lock-v1 payload-v2 "$work/pin" > "$work/extracted"
cmp "$work/lock" "$work/extracted"
reject 1 evidence-lock-v1 payload "$work/pin"
sed 's|payload/2 |payload/1 |' "$work/pin" > "$work/v1"
reject 1 evidence-lock-v1 payload-v2 "$work/v1"
reject 3 source-payload-candidate-v1 "$pkg"
grep -Fx 'Cannot establish __std_xorshift64::@example1#d.example.2' "$work/diagnostic" > /dev/null
reject 3 issue-payload-v1 "$pkg" "$work/v1"
reject 1 issue-payload-v2 "$pkg" "$work/v1"
reject 1 source-payload-v1 "$pkg" "$work/pin" "$work/evidence"
reject 1 source-payload-v2 "$pkg" "$work/v1" "$work/evidence"

# Even an exact v1 binding supplied with a canonical receipt must
# leave the first wrapping product open in that revision.
old=sha256:$( { printf 'makoto.payload-selection.v1\000'; cat "$work/v1"; } | digest)
awk -F'"' -v old="$old" 'BEGIN { OFS=FS } { $4=old; $16="makoto-payload-selection/1"; print }' \
    "$work/evidence" > "$work/old"
reject 1 source-payload-v1 "$pkg" "$work/v1" "$work/old"
grep -Fx 'Cannot replay __std_xorshift64::@example1#d.example.2' "$work/diagnostic" > /dev/null
sed 's/"method":1227}/"method":1}/' "$work/evidence" > "$work/other"
sed 's/"method":1227}/"method":01227}/' "$work/evidence" > "$work/padded"
sed 's/"method":1227}/"method":65535}/' "$work/evidence" > "$work/unknown"
sed 's/selection\/2/selection\/1/' "$work/evidence" > "$work/previous"
sed '1s/"method":[0-9]*}/"method":1227}/' "$work/evidence" > "$work/wrong_goal"
cat "$work/evidence" "$work/evidence" > "$work/extra"
for bad in other padded unknown previous wrong_goal extra; do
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
    tag=draw
    printf '%s\n' 'mod xorshift64;' "use xorshift64::$tag;" 'fn main() {}' > "$dir/src/main.mkt"
    sed "$2" "$standard/xorshift64.mkt" > "$dir/src/xorshift64.mkt"
    sed "$3" "$standard/xorshift64.spec.mkt" > "$dir/src/xorshift64.spec.mkt"
    if test "$1" != baseline && cmp -s "$standard/xorshift64.mkt" "$dir/src/xorshift64.mkt" &&
        cmp -s "$standard/xorshift64.spec.mkt" "$dir/src/xorshift64.spec.mkt"; then
        echo "No mutation for $1" >&2
        exit 1
    fi
}
refuse() {
    variant "$@"
    reject 1 source-payload-candidate-v2 "$dir"
}
variant baseline '' ''
variant upper 's/<<% 25/<<% 24/' ''
variant rename 's/cursor/clock/g' 's/cursor/clock/g'
variant plain '' 's/u64::MAX/18446744073709551615/'
variant typed '' 's/\[0\] => \[0\]/[0u64] => [0u64]/'
variant repeated '' 's/\[0\] => \[0\]/[0u64;1] => [0u64;1]/'
variant multiplier 's/0x2545f4914f6cdd1d/0x2545f4914f6cdd1e/' 's/0x2545f4914f6cdd1d/0x2545f4914f6cdd1e/'
variant bad_shift 's/<<% 25/<<% 64/' ''
variant bad_body 's/0x2545f4914f6cdd1d/0x2545f4914f6cdd1e/' ''
variant bad_post '' 's/0x2545f4914f6cdd1d/0x2545f4914f6cdd1e/'
variant bad_index '' 's/cursor\[0\]/cursor[1]/'
variant bad_result '' 's/admits 0/admits 1/'
variant bad_polarity '' 's/forbids/admits/'
variant bad_state '' 's/=> \[33554433\]/=> [33554432]/'
refuse bad_constant '' 's/0x2545f4914f6cdd1d/18446744073709551616/'
refuse bad_operand '' 's/0x2545f4914f6cdd1d/1usize/'
refuse signed '' 's/0x2545f4914f6cdd1d/1i64/'
refuse bad_owner '' 's/cursor\[0\]/other[0]/'
refuse wrong_size 's/; 1/; 2/' 's/; 1/; 2/'
refuse incorrect_mutability 's/&mut /\&/' 's/&mut /\&/'
refuse incorrect_result 's/-> u64/-> usize/' 's/-> u64/-> usize/'
refuse wrong_storage 's/\[u64;/[usize;/' 's/\[u64;/[usize;/'
refuse nested '' 's/\*% 0x2545f4914f6cdd1d/*% 1 *% 2/'
refuse missing '' 's/\*% 0x2545f4914f6cdd1d/*%/'
refuse invalid_state '' 's/u64::MAX/usize::MAX/'
refuse invalid_after '' 's/=> \[33554433\]/=> [33554433usize]/'
refuse too_many '' 's/=> \[33554433\]/=> [33554433,0]/'
refuse too_few '' 's/=> \[33554433\]/=> []/'
refuse invalid_repeat '' 's/=> \[33554433\]/=> [33554433u64;2]/'
refuse missing_state '' 's/\[1\] => \[33554433\]/[1]/'
refuse bad_operator '' 's/result ==/result !=/'
refuse unknown_index '' 's/cursor\[0\]/cursor[k]/'

# Replace all changed statement hashes and the package binding in the
# original evidence. The proof method must fail on the changed proposition.
verified=0
refused=0
while read -r name status key log input archive count; do
    dir=$work/$name
    test "$count" = 25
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
test "$refused" = 8
echo 'std::xorshift64 and 6 explicit packages replayed 25 claims each. Eight false goals and 18 unsupported inputs were rejected.'
