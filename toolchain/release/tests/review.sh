#!/bin/sh
# Review quorums of one library, checked through the release driver.
# usage: review.sh PROGRAM NEW_DIRECTORY
# review.expected has what the last Rust kamotsu that signed releases used
# answered to `verify` with the same policies and review directories, after
# the name of each case. rates/ is a release that it built and accepted. The
# keys are the deterministic ones of its own tests.
set -eu
program=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
mkdir "$2"
cd "$2"
a=ea4a6c63e29c520abef5507b132ec5f9954776aebebe7b92421eea691446d22c
b=1398f62c6d1a457c51ba6a4b5f3dbd2f69fca93216218dc8997e416bd17d93ca
all=$here/rates/approvals
mkdir good one swapped long link directory group
cp "$all"/*.sig good
cp "$all/$a.sig" one
cp "$all/$a.sig" "swapped/$a.sig"
cp "$all/$a.sig" "swapped/$b.sig"
cp "$all"/*.sig long
printf '\0' >> "long/$a.sig"
cp "$all/$b.sig" link
ln -s "$all/$a.sig" "link/$a.sig"
cp "$all/$b.sig" directory
mkdir "directory/$a.sig"
cp -R good group/10472d43ff061045828c240a191f1107400fb6d118f9f76f373f1147de405e48
policy() { printf "[specification]\nreview_attestations = %s\nreviewers = [%s]\n" "$2" "$3" > "$1.toml"; }
policy two 2 "'ed25519:$a','ed25519:$b'"
policy three 3 "'ed25519:$a','ed25519:$b'"
policy weak 1 "'ed25519:0100000000000000000000000000000000000000000000000000000000000000'"
policy pointless 1 "'ed25519:0200000000000000000000000000000000000000000000000000000000000000'"
policy short 1 "'ed25519:ABC'"
policy other 1 "'rsa:x'"
: > empty.toml

ask() {
    name=$1
    shift
    status=0
    "$program" --json approve "$here/rates/package.json" "$@" > answer 2> errors || status=$?
    [ ! -s errors ] || { cat errors >&2; exit 1; }
    sed -n 's/^.*"message":"\(.*\)","notes":.*$/\1/p; /"kind":"review-/p' answer | sed "s/^/$name $status /" >> answers
}
cases() {
    ask none
    ask unreviewed --unreviewed
    ask no-policy --reviews good
    ask no-reviews --policy two.toml
    ask no-reviewers --policy empty.toml --reviews good
    ask both --policy two.toml --reviews good
    ask one --policy two.toml --reviews one
    ask swapped --policy two.toml --reviews swapped
    ask long --policy two.toml --reviews long
    ask link --policy two.toml --reviews link
    ask directory --policy two.toml --reviews directory
    ask missing --policy two.toml --reviews missing
    ask file --policy two.toml --reviews two.toml
    ask weak --policy weak.toml --reviews good
    ask pointless --policy pointless.toml --reviews good
    ask short --policy short.toml --reviews good
    ask other --policy other.toml --reviews good
    ask three --policy three.toml --reviews good
}
cases
# `verify` has no option for the reviews of a workspace.
sed -n 's/^both /group /p; s/^missing /group-missing /p; s/^file /group-file /p' "$here/review.expected" > group.expected
sed -n 's/^group-/nested-/p' group.expected > nested.expected
cat "$here/review.expected" group.expected nested.expected > expected
ask group --policy two.toml --reviews group --workspace-reviews
ask group-missing --policy two.toml --reviews good --workspace-reviews
ask group-file --policy two.toml --reviews two.toml --workspace-reviews
ask nested-missing --policy two.toml --reviews good/absent/nested
ask nested-file --policy two.toml --reviews two.toml/absent/nested
cmp expected answers || { diff expected answers >&2; exit 1; }

"$program" --json review "$here/rates/package.json" payload.json > shown
cmp payload.json "$here/rates/payload.json"
grep -q '"digest":"sha256:10472d43ff061045828c240a191f1107400fb6d118f9f76f373f1147de405e48"' shown
if "$program" review "$here/rates/package.json" payload.json > shown 2>&1; then exit 1; fi
grep -q '^error\[O0915\]: cannot create payload.json: File exists' shown
id=sha256:10472d43ff061045828c240a191f1107400fb6d118f9f76f373f1147de405e48
"$program" approve "$here/rates/package.json" --policy two.toml --reviews good --expect-review $id > shown 2>&1
grep -q "Kotowari  matched reviewed specification $id" shown
if "$program" approve "$here/rates/package.json" --policy two.toml --reviews good --expect-review "${id%8}9" > shown 2>&1; then exit 1; fi
grep -q "^error\[O0915\]: reviewed specification ${id%8}9 differs from $id" shown
echo "reviews: $(wc -l < answers | tr -d ' ') cases"
