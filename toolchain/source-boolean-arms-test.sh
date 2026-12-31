#!/bin/sh
# Compare std::arm64_flags pairs and Boolean matches with
# source inventories independently observed on the bootstrap compiler.
set -eu
export LC_ALL=C
derive=$1
driver=$2
test "$#" = 3
standard=$3
fixtures=$(dirname "$0")/maintainer/boolean-arms
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-boolean-arms.XXXXXXXX")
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
printf '%s\n' 'use std::arm64_flags::arithmetic;' 'fn main() {}' > "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$work/lock"
"$driver" locked "$pkg" "$work/lock" > "$work/input"
seed=f40ff5fcce94e8dab07c416a8588a4dcce4223901b549a758a0af1c040ed7560
source=f39e1914a18d57aa4a325614d878b8dfeec52ab272a6354143f199b1439c39d8
archive=b82dac17cd1e5aa74997650d4487c50d8d31b7324eb2a4f6000e99e0ef395e72
printf 'makoto-seed/1 sha256:%s\n' "$seed" > "$work/expected"
cmp "$work/lock" "$work/expected"
test "$(digest < "$work/input")" = "$source"
printf 'makoto-source-payload/2 sha256:%s sha256:%s sha256:%s 74\n' "$seed" "$source" "$archive" > "$work/expected"
check() {
    "$derive" source-payload-candidate-v2 "$1" > "$work/pin"
    cmp "$work/pin" "$work/expected"
    "$derive" issue-payload-v2 "$1" "$work/pin" > "$work/evidence"
    "$derive" source-payload-v2 "$1" "$work/pin" "$work/evidence" > "$work/verified"
    grep -Fx '74 declared source payload proofs independently replayed.' "$work/verified" > /dev/null
}
check "$pkg"
cp "$work/evidence" "$work/imported"
sed '$d' "$work/evidence" > "$work/short"
reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/short"

test "$(grep -c '"method":1281}' "$work/evidence")" = 1
test "$(grep -c '"method":1282}' "$work/evidence")" = 2
"$derive" evidence-lock-v1 payload-v2 "$work/pin" > "$work/extracted"
cmp "$work/lock" "$work/extracted"
reject 1 evidence-lock-v1 payload "$work/pin"
sed 's|payload/2 |payload/1 |' "$work/pin" > "$work/v1"
reject 1 evidence-lock-v1 payload-v2 "$work/v1"
reject 3 source-payload-candidate-v1 "$pkg"
grep -Fx 'Cannot establish __std_arm64_flags::arithmetic#s35.postcondition.1' "$work/diagnostic" > /dev/null
reject 3 issue-payload-v1 "$pkg" "$work/v1"
reject 1 issue-payload-v2 "$pkg" "$work/v1"
reject 1 source-payload-v1 "$pkg" "$work/pin" "$work/evidence"
reject 1 source-payload-v2 "$pkg" "$work/v1" "$work/evidence"

# Even an exact v1 binding supplied with a canonical receipt must
# leave the returned pair assertion open in that revision.
old=sha256:$( { printf 'makoto.payload-selection.v1\000'; cat "$work/v1"; } | digest)
awk -F'"' -v old="$old" 'BEGIN { OFS=FS } { $4=old; $16="makoto-payload-selection/1"; print }' \
    "$work/evidence" > "$work/old"
reject 1 source-payload-v1 "$pkg" "$work/v1" "$work/old"
grep -Fx 'Cannot replay __std_arm64_flags::arithmetic#s35.postcondition.1' "$work/diagnostic" > /dev/null
sed 's/"method":1281}/"method":1}/' "$work/evidence" > "$work/other"
sed 's/"method":1281}/"method":01281}/' "$work/evidence" > "$work/padded"
sed 's/"method":1281}/"method":65535}/' "$work/evidence" > "$work/unknown"
sed 's/selection\/2/selection\/1/' "$work/evidence" > "$work/previous"
sed '1s/"method":[0-9]*}/"method":1281}/' "$work/evidence" > "$work/wrong_goal"
cat "$work/evidence" "$work/evidence" > "$work/extra"
sed 's/"method":1281}/"method":5}/' "$work/evidence" > "$work/unreduced"
sed 's/"method":1282}/"method":2}/' "$work/evidence" > "$work/binder"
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
    tag=arithmetic
    printf '%s\n' 'mod arm64_flags;' "use arm64_flags::$tag;" 'fn main() {}' > "$dir/src/main.mkt"
    sed "$2" "$standard/arm64_flags.mkt" > "$dir/src/arm64_flags.mkt"
    sed "$3" "$standard/arm64_flags.spec.mkt" > "$dir/src/arm64_flags.spec.mkt"
    if test "$1" != baseline && cmp -s "$standard/arm64_flags.mkt" "$dir/src/arm64_flags.mkt" &&
        cmp -s "$standard/arm64_flags.spec.mkt" "$dir/src/arm64_flags.spec.mkt"; then
        echo "No mutation for $1" >&2
        exit 1
    fi
}
refuse() {
    variant "$@"
    reject 1 source-payload-candidate-v2 "$dir"
}
variant baseline '' ''
variant local 's/flags/encoded/g' ''
variant binder 's/positive/answer/g' ''
variant parameter 's/subtract/take_away/g' 's/subtract/take_away/g'
variant spelling 's/0xffffffffu64/4294967295u64/' ''
variant joined 's/4 => c \&\& !z/4 => !z \&\& c/' ''
variant reversed 's/\[value,flags\]/[flags,value]/' ''
variant unrelated 's/\[value,flags\]/[flags,mask]/' ''
variant invalid_none '' 's/condition(16,0) == None/condition(15,0) == None/'
variant wrong_none '' 's/condition(0,16) == None/condition(0,15) == None/'
variant polarity '' 's/condition(16,0) forbids Some/condition(16,0) admits Some/'
variant large '' 's/== \[0,4\]/== [0,16]/'
refuse duplicate 's/1 => c/0 => c/' ''
refuse gap 's/1 => c/2 => c/' ''
refuse wide 's/1 => c/4294967296 => c/' ''
refuse negative 's/1 => c/-1 => c/' ''
refuse reordered 's/0 => z, 1 => c/1 => c, 0 => z/' ''
refuse missing 's/, _ => true,/,/' ''
refuse stale 's/1 => c/1 => missing/' ''
refuse wrong_arm 's/1 => c/1 => code/' ''
refuse early_wild 's/1 => c/_ => c/' ''
refuse invalid_term 's/1 => c/1 => 10/' ''
refuse duplicate_result 's/\[value,flags\]/[value,value,flags]/' ''
refuse wrong_result 's/return Some(true)/return Some(2)/' ''
refuse wrong_bool '' 's/Some(true)/Some(1)/'
refuse wrong_type '' 's/Option<bool>/Option<u16>/'
refuse bad_return 's/\[value,flags\]/[value,positive]/' ''

# Replace all changed statement hashes and the package binding in the
# original evidence. The proof method must fail on the changed proposition.
verified=0
refused=0
while read -r name status key log input archive count; do
    dir=$work/cases/$name
    test "$count" = 74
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
echo 'std::arm64_flags and 6 explicit packages replayed 74 claims each. Six false goals and 15 unsupported inputs were rejected.'
