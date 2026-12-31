#!/bin/sh
# check.sh TOOLS_DIR MAKOTOC PREBUILT_PARTS
# Run from dynamic/package-check.sh to share its checked compiler and interpreter.
set -eu
[ "$#" -eq 3 ] || exit 2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-records.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
MAKOTO_TOOLS=$1
LEARN_FRONT=$2
LEARN_PARTS=$3
export MAKOTO_TOOLS LEARN_FRONT LEARN_PARTS
measure=$LEARN_PARTS/general-measure
fixtures=$here/fixtures
sh "$here/build.sh" "$MAKOTO_TOOLS/makoto-seed" "$tmp/study" "$tmp/tests"
"$tmp/tests"

# The two generated expressions are independent of search. A novel length
# and an unseen left.right edge must return the teacher sentinels.
mkdir -p "$tmp/std" "$tmp/package/src"
cp "$root/std/intrinsics.spec.mkt" "$tmp/std/"
cp "$here/../dynamic/fixture.toml" "$tmp/package/Kamotsu.toml"
cp "$fixtures/base.mkt" "$tmp/package/src/main.mkt"
"$tmp/study" >> "$tmp/package/src/main.mkt"
"$LEARN_FRONT" emit-core --std "$tmp/std" "$tmp/package" > "$tmp/fixture.core"
"$measure" probe "$tmp/fixture.core" main::fitted "$fixtures/nodes.json" > "$tmp/list"
printf '%s\n' 0 1 2 700 | cmp - "$tmp/list"
"$measure" probe "$tmp/fixture.core" main::fitted_tree "$fixtures/trees.json" > "$tmp/branches"
printf '%s\n' 4 10 23 33 900 | cmp - "$tmp/branches"

learn() { sh "$here/../general/learn.sh" "$@"; }
# Check both root wrappers on real package calls. A present zero is
# distinguishable from null only through the learned presence bit.
mkdir -p "$tmp/roots/src"
cp "$fixtures"/roots*.mkt "$tmp/roots/src/"
cp "$here/../dynamic/fixture.toml" "$tmp/roots/Kamotsu.toml"
printf '\n[library]\nmodules = ["roots"]\n' >> "$tmp/roots/Kamotsu.toml"
learn "$tmp/roots" --item roots::present --as roots::detected --inputs "$fixtures/nodes.json" \
    --architecture affine --max-error 0 --out "$tmp/optional"
jq -e '.model.active_features == ["root?"] and .validation.exact == 4 and
    .validation.package_checks == 3' "$tmp/optional/learn.json" >/dev/null
jq 'map(select(. != null))' "$fixtures/nodes.json" > "$tmp/boxed.json"
learn "$tmp/optional" --item roots::reading --as roots::estimate --inputs "$tmp/boxed.json" \
    --architecture affine --max-error 0 --out "$tmp/boxed"
jq -e '.model.active_features == ["root.sample"] and .validation.exact == 3 and
    .validation.package_checks == 3' "$tmp/boxed/learn.json" >/dev/null
cmp "$fixtures/roots.spec.mkt" "$tmp/boxed/src/roots.spec.mkt"

history=$root/examples/learn-recursive
learn "$history" --item history::score --as history::preview --inputs "$history/histories.json" \
    --selection static --architecture affine --max-error 0 --out "$tmp/history"
cmp "$history/src/history.spec.mkt" "$tmp/history/src/history.spec.mkt"
jq -e '.model.encoder == "recursive" and .model.family == "affine" and
    .model.features == ["root.value","root.tail?","root.tail.value"] and
    .model.linear == {"weights":[2,0,1],"bias":0} and .model.divisor == 1 and
    .model.active_features == ["root.value","root.tail.value"] and
    .validation.inputs_digest == "sha256:56d03873d56a681885f9961000196f522819a813d7456849433a0a1644843888" and
    .validation.exact == 12 and .validation.inputs == 12 and .validation.package_checks == 9 and
    .validation.exhaustive == false and (has("proof") | not)' "$tmp/history/learn.json" >/dev/null
tree=$root/examples/learn-tree
# Either branch fits nine columns alone. Together their union takes 17.
jq -n 'def side($link): reduce range(5) as $i
    (null; . as $tail | {value:0,left:null,right:null} | .[$link] = $tail);
    [side("left"),side("right")]' > "$tmp/wide.json"
"$LEARN_FRONT" emit-core --std "$tmp/std" "$tree" > "$tmp/tree.core"
if "$measure" record "$tmp/tree.core" tree::score tree::preview --inputs "$tmp/wide.json" 0 \
    > "$tmp/labels" 2> "$tmp/diagnostic"; then exit 1; fi
test ! -s "$tmp/labels"
grep -qF '16 coordinates' "$tmp/diagnostic"
if "$measure" record "$tmp/tree.core" tree::score tree::preview --samples 16 0 \
    > "$tmp/labels" 2> "$tmp/diagnostic"; then exit 1; fi
test ! -s "$tmp/labels"
# Neither reordered observations nor a sequence-only mode may consume this batch.
"$measure" record "$tmp/tree.core" tree::score tree::preview --inputs "$tree/trees.json" 0 > "$tmp/labels"
jq 'reverse' "$tree/trees.json" > "$tmp/reversed.json"
reject_fit() {
    if "$LEARN_PARTS/general-fit" "$1" "$tmp/labels" score preview --inputs "$2" 0 \
        "$tree/src/tree.mkt" "$tmp/model" > "$tmp/code" 2> "$tmp/diagnostic"; then exit 1; fi
    test ! -s "$tmp/code"
    test ! -e "$tmp/model"
}
reject_fit affine "$tmp/reversed.json"
reject_fit fold "$tree/trees.json"
learn "$tree" --item tree::score --as tree::preview --inputs "$tree/trees.json" \
    --selection static --architecture auto --max-error 0 --out "$tmp/tree"
cmp "$tree/src/tree.spec.mkt" "$tmp/tree/src/tree.spec.mkt"
jq -e '.model.encoder == "recursive" and .model.family == "affine" and
    .model.features == ["root.value","root.left?","root.left.value","root.right?","root.right.value"] and
    .model.linear == {"weights":[1,0,2,0,1],"bias":0} and .model.divisor == 1 and
    .model.active_features == ["root.value","root.left.value","root.right.value"] and
    .validation.inputs_digest == "sha256:782d8a7874cfc713bd0cd89ac0f909c10e8d5ae4020a419ace15d66e7086954a" and
    .validation.exact == 16 and .validation.inputs == 16 and .validation.package_checks == 6 and
    .validation.exhaustive == false and (has("proof") | not)' "$tmp/tree/learn.json" >/dev/null
echo 'Recursive records passed the column, branch, fallback and package checks.'
