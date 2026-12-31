#!/bin/sh
# Compare std::shell_words and byte terminators with
# source inventories independently observed on the bootstrap compiler.
set -eu
export LC_ALL=C
derive=$1
driver=$2
test "$#" = 3
standard=$3
fixtures=$(dirname "$0")/maintainer/terminators
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-terminators.XXXXXXXX")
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
printf '%s\n' 'use std::shell_words::split;' 'fn main() {}' > "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$work/lock"
"$driver" locked "$pkg" "$work/lock" > "$work/input"
seed=e8c5b53eab0d187c327c2a820fc520ded4c55b80bcfeba4a3b10215250294f10
source=e52eb825378db43c0a1d5e1d4f7a3e9cf83943dcade2853909efee88deefa08d
archive=880dfa7b061d5dd36717ff60280716873967185e28a13be53f03dd889167b4dc
printf 'makoto-seed/1 sha256:%s\n' "$seed" > "$work/expected"
cmp "$work/lock" "$work/expected"
test "$(digest < "$work/input")" = "$source"
printf 'makoto-source-payload/2 sha256:%s sha256:%s sha256:%s 46\n' "$seed" "$source" "$archive" > "$work/expected"
check() {
    "$derive" source-payload-candidate-v2 "$1" > "$work/pin"
    cmp "$work/pin" "$work/expected"
    "$derive" issue-payload-v2 "$1" "$work/pin" > "$work/evidence"
    "$derive" source-payload-v2 "$1" "$work/pin" "$work/evidence" > "$work/verified"
    grep -Fx '46 declared source payload proofs independently replayed.' "$work/verified" > /dev/null
}
check "$pkg"
cp "$work/evidence" "$work/imported"
sed '$d' "$work/evidence" > "$work/short"
reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/short"

test "$(grep -c '"method":1249}' "$work/evidence")" = 1
test "$(grep -c '"method":1248}' "$work/evidence")" = 8
test "$(grep -c '"method":1250}' "$work/evidence")" = 1
"$derive" evidence-lock-v1 payload-v2 "$work/pin" > "$work/extracted"
cmp "$work/lock" "$work/extracted"
reject 1 evidence-lock-v1 payload "$work/pin"
sed 's|payload/2 |payload/1 |' "$work/pin" > "$work/v1"
reject 1 evidence-lock-v1 payload-v2 "$work/v1"
reject 3 source-payload-candidate-v1 "$pkg"
grep -Fx 'Cannot establish __std_shell_words::split#d.spec_wf.1' "$work/diagnostic" > /dev/null
reject 3 issue-payload-v1 "$pkg" "$work/v1"
reject 1 issue-payload-v2 "$pkg" "$work/v1"
reject 1 source-payload-v1 "$pkg" "$work/pin" "$work/evidence"
reject 1 source-payload-v2 "$pkg" "$work/v1" "$work/evidence"

# Even an exact v1 binding supplied with a canonical receipt must
# leave the first nonempty index open in that revision.
old=sha256:$( { printf 'makoto.payload-selection.v1\000'; cat "$work/v1"; } | digest)
awk -F'"' -v old="$old" 'BEGIN { OFS=FS } { $4=old; $16="makoto-payload-selection/1"; print }' \
    "$work/evidence" > "$work/old"
reject 1 source-payload-v1 "$pkg" "$work/v1" "$work/old"
grep -Fx 'Cannot replay __std_shell_words::split#d.spec_wf.1' "$work/diagnostic" > /dev/null
sed 's/"method":1249}/"method":1}/' "$work/evidence" > "$work/other"
sed 's/"method":1249}/"method":01249}/' "$work/evidence" > "$work/padded"
sed 's/"method":1249}/"method":65535}/' "$work/evidence" > "$work/unknown"
sed 's/selection\/2/selection\/1/' "$work/evidence" > "$work/previous"
sed '2s/"method":[0-9]*}/"method":1249}/' "$work/evidence" > "$work/wrong_goal"
cat "$work/evidence" "$work/evidence" > "$work/extra"
sed 's/"method":1248}/"method":5}/' "$work/evidence" > "$work/unreduced"
sed 's/"method":1250}/"method":2}/' "$work/evidence" > "$work/binder"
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
    tag=split
    printf '%s\n' 'mod shell_words;' "use shell_words::$tag;" 'fn main() {}' > "$dir/src/main.mkt"
    sed "$2" "$standard/shell_words.mkt" > "$dir/src/shell_words.mkt"
    sed "$3" "$standard/shell_words.spec.mkt" > "$dir/src/shell_words.spec.mkt"
    if test "$1" != baseline && cmp -s "$standard/shell_words.mkt" "$dir/src/shell_words.mkt" &&
        cmp -s "$standard/shell_words.spec.mkt" "$dir/src/shell_words.spec.mkt"; then
        echo "No mutation for $1" >&2
        exit 1
    fi
}
refuse() {
    variant "$@"
    reject 1 source-payload-candidate-v2 "$dir"
}
variant baseline '' ''
variant alias 's/line/input/g' 's/line/input/g'
variant local 's/words/output/g' ''
variant capture '' 's/words/output/g'
variant compact '' '30s/,$//'
variant trailing '' 's/98, 99, 0\]/98, 99, 0,]/'
variant spec_index '' 's/words.len() - 1/words.len() - 2/'
variant empty '' 's/words.len() == 0/words.len() == 1/'
variant read 's/n > 0 \&\&/n > 1 \&\&/' ''
variant next 's/words\[n - 1\] != 0/words[n - 1] == 0/' ''
variant wrong_last '' 's/98, 99, 0\]/98, 99, 42]/'
variant too_long '' 's/Some(\[\])/Some([0,0,0,0,0])/'
variant wrong_none '' 's/admits None;/forbids None;/'
variant polarity '' 's/forbids Some(\[97\])/admits Some([97])/'
refuse double '' 's/98, 99, 0\]/98, 99, 0,,]/'
refuse leading '' 's/98, 99, 0\]/98, 99, ,0]/'
refuse missing '' 's/98, 99, 0\]/98, 99 0]/'
refuse empty_item '' 's/Some(\[\])/Some([,])/'
refuse wide '' 's/98, 99, 0\]/98, 99, 256]/'
refuse negative '' 's/98, 99, 0\]/98, 99, -1]/'
refuse wrong_width '' 's/98, 99, 0\]/98, 99, 0u64]/'
refuse expression '' 's/98, 99, 0\]/98, 99, 0+0]/'
refuse repeat '' 's/Some(\[\])/Some([0;1])/'
refuse ellipsis '' 's/98, 99, 0\]/98, 99, ..]/'
refuse no_value '' 's/Some(\[\])/Some()/'
refuse extra '' 's/Some(\[\])/Some([],[])/'
refuse wrong_payload '' 's/Option<Vec<u8>>/Option<Vec<u64>>/'
refuse stale '' 's/words\[words.len()/words[other.len()/'
refuse unknown 's/Some(words)/Some(missing)/' ''

# Replace all changed statement hashes and the package binding in the
# original evidence. The proof method must fail on the changed proposition.
verified=0
refused=0
while read -r name status key log input archive count; do
    dir=$work/cases/$name
    test "$count" = 46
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
echo 'std::shell_words and 6 explicit packages replayed 46 claims each. Eight false goals and 15 unsupported inputs were rejected.'
