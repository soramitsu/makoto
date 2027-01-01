#!/bin/sh
# Compare std::json record projections and loop exits with
# source inventories independently observed on the bootstrap compiler.
set -eu
export LC_ALL=C
derive=$1
driver=$2
test "$#" = 3
standard=$3
fixtures=$(dirname "$0")/maintainer/record-progress
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-record-progress.XXXXXXXX")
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
printf '%s\n' 'use std::json::end;' 'fn main() {}' > "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$work/lock"
"$driver" locked "$pkg" "$work/lock" > "$work/input"
seed=db0523cb8ef006c306ceb81d9966597ef42fe7b424884af7781e3fa6bcf6e926
source=8486bb6cb103067689090515dadee91f0a28569032a4f91577c3e197386606e7
archive=6afc23c0f7ca2a55255abf10e5b19ddf4c52fea972d296f56b77fb2a9f6a351d
printf 'makoto-seed/1 sha256:%s\n' "$seed" > "$work/expected"
cmp "$work/lock" "$work/expected"
test "$(digest < "$work/input")" = "$source"
printf 'makoto-source-payload/2 sha256:%s sha256:%s sha256:%s 190\n' "$seed" "$source" "$archive" > "$work/expected"
check() {
    "$derive" source-payload-candidate-v2 "$1" > "$work/pin"
    cmp "$work/pin" "$work/expected"
    "$derive" issue-payload-v2 "$1" "$work/pin" > "$work/evidence"
    "$derive" source-payload-v2 "$1" "$work/pin" "$work/evidence" > "$work/verified"
    grep -Fx '190 declared source payload proofs independently replayed.' "$work/verified" > /dev/null
}
check "$pkg"
cp "$work/evidence" "$work/imported"
sed '$d' "$work/evidence" > "$work/short"
reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/short"

test "$(grep -c '"method":1251}' "$work/evidence")" = 2
"$derive" evidence-lock-v1 payload-v2 "$work/pin" > "$work/extracted"
cmp "$work/lock" "$work/extracted"
reject 1 evidence-lock-v1 payload "$work/pin"
sed 's|payload/2 |payload/1 |' "$work/pin" > "$work/v1"
reject 1 evidence-lock-v1 payload-v2 "$work/v1"
reject 3 source-payload-candidate-v1 "$pkg"
grep -Fx 'Cannot establish __std_json::count#s22.invariant_preserved.1' "$work/diagnostic" > /dev/null
reject 3 issue-payload-v1 "$pkg" "$work/v1"
reject 1 issue-payload-v2 "$pkg" "$work/v1"
reject 1 source-payload-v1 "$pkg" "$work/pin" "$work/evidence"
reject 1 source-payload-v2 "$pkg" "$work/v1" "$work/evidence"

# Even an exact v1 binding supplied with a canonical receipt must
# leave the loop preservation proof open in that revision.
old=sha256:$( { printf 'makoto.payload-selection.v1\000'; cat "$work/v1"; } | digest)
awk -F'"' -v old="$old" 'BEGIN { OFS=FS } { $4=old; $16="makoto-payload-selection/1"; print }' \
    "$work/evidence" > "$work/old"
reject 1 source-payload-v1 "$pkg" "$work/v1" "$work/old"
grep -Fx 'Cannot replay __std_json::count#s22.invariant_preserved.1' "$work/diagnostic" > /dev/null
sed 's/"method":1251}/"method":1}/' "$work/evidence" > "$work/other"
sed 's/"method":1251}/"method":01251}/' "$work/evidence" > "$work/padded"
sed 's/"method":1251}/"method":65535}/' "$work/evidence" > "$work/unknown"
sed 's/selection\/2/selection\/1/' "$work/evidence" > "$work/previous"
sed '2s/"method":[0-9]*}/"method":1251}/' "$work/evidence" > "$work/wrong_goal"
cat "$work/evidence" "$work/evidence" > "$work/extra"
sed 's/"method":1251}/"method":5}/' "$work/evidence" > "$work/unreduced"
sed 's/"method":1251}/"method":2}/' "$work/evidence" > "$work/binder"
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
    tag=end
    printf '%s\n' 'mod json;' "use json::$tag;" 'fn main() {}' > "$dir/src/main.mkt"
    sed "$2" "$standard/json.mkt" > "$dir/src/json.mkt"
    sed "$3" "$standard/json.spec.mkt" > "$dir/src/json.spec.mkt"
    if test "$1" != baseline && cmp -s "$standard/json.mkt" "$dir/src/json.mkt" &&
        cmp -s "$standard/json.spec.mkt" "$dir/src/json.spec.mkt"; then
        echo "No mutation for $1" >&2
        exit 1
    fi
}
refuse() {
    variant "$@"
    reject 1 source-payload-candidate-v2 "$dir"
}
variant baseline '' ''
variant local 's/entry/record/g;s/pair/combined/g' ''
variant payload 's/Element/ArrayItem/g' 's/Element/ArrayItem/g'
variant field 's/\.next/\.offset/g;s/next: next/offset: next/g' 's/\.next/\.offset/g;s/next:/offset:/g'
variant alias 's/let array = json/let selected = json/;s/(array \&\&/(selected \&\&/;s/(!array \&\&/(!selected \&\&/;s/if array {/if selected {/' ''
variant index 's/let mut n = 0usize/let mut total = 0usize/;s/invariant n <= p/invariant total <= p/;s/return Some(n)/return Some(total)/;s/n += 1/total += 1/' ''
variant stuck 's/p = entry.next;/p = entry.start;/' ''
variant wrong_field 's/p = pair.next;/p = pair.key;/' ''
variant too_many 's/n += 1;/n += 2;/' ''
variant bad_invariant 's/invariant n <= p/invariant n < pos/' ''
variant end_offset '' 's/end(b"\[", 0) == 0/end(b"[", 0) == 2/'
variant count_bound '' 's/count(b"\[\]", 0) == Some(0)/count(b"[]", 0) == Some(3)/'
refuse unclosed 's/== 93 { break; }/== 93 { break }/' ''
refuse extra_break 's/if left == 0 { return i; }/if left == 0 { break; }/' ''
refuse changed_exit 's/let comma = end(\&json, i);/i += 1; let comma = end(\&json, i);/' ''
refuse break_label 's/== 93 { break; }/== 93 { break label; }/' ''
refuse bad_name 's/let entry = element/let p = element/' ''
refuse wrong_record 's/Some(Member/Some(Element/' ''
refuse wrong_none 's/Some(Element/Some(Member/' ''
refuse third '' 's/pub struct Member/pub struct Other { pub a: usize, } pub struct Member/'
refuse private '' 's/pub start: usize/start: usize/'
refuse duplicate '' 's/pub next: usize/pub limit: usize/'
refuse wide '' 's/pub start: usize/pub start: u64/'
refuse extra_result 's/let m = member/let m = element/' ''
refuse bad_alias 's/let entry = element/let entry = missing/' ''
refuse wrong_payload '' 's/Some(Member/Some(Element/'
refuse unknown '' 's/Option<Member>/Option<Unknown>/'

# Replace all changed statement hashes and the package binding in the
# original evidence. The proof method must fail on the changed proposition.
verified=0
refused=0
while read -r name status key log input archive count; do
    dir=$work/cases/$name
    test "$count" = 190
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
echo 'std::json and 6 explicit packages replayed 190 claims each. Six false goals and 15 unsupported inputs were rejected.'
