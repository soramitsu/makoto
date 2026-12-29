#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/binding_controls
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
cases=$here/cases.json
"$bin" plan "$cases" > requests.json
jq -e '(.packages | length) == 5 and (.cases | length) == 27 and
       (.cases | all(length == 3)) and (has("outcomes") | not)' requests.json >/dev/null
# The integration test observes real builds and bindings. Exercise the verdict
# separately here so that changing any single observation must fail closed.
jq '{staging:["windows","core_sources",true,true,true],
     refused:[true,true,true,true,true],results:[.outcomes as $r | .cases[] | $r[.[3]]]}' "$cases" > obs
tree=$here/../core_tree
manifest=$tree/Kamotsu.toml
code=$tree/src/core_tree.mkt
spec=$tree/src/core_tree.spec.mkt
verify() {
    "$bin" verify "$cases" "$1" "$manifest" "$manifest" "$code" "$2" "$spec" "$spec"
}
verify obs "$code" > result
grep -q 'Matched 27 Core binding outcomes' result
refuse() {
    rc=0
    "$@" > partial 2> error || rc=$?
    test "$rc" = 1
    test ! -s partial
    test -s error
}
for change in 'del(.cases[0])' '.cases[3][0]="unknown"' '.cases[2][1]="missing"'; do
    jq "$change" "$cases" > changed
    refuse "$bin" plan changed
done
refuse verify obs "$spec"
grep -q 'staged dependency differs' error
for change in '.staging[3]=false' '.refused[1]=false' 'del(.results[2])' \
    '.results[0][1]="other"' '.results[25]=["ok",{}]' \
    '.results[26]=["ok",{}]' '.results[25]=.results[26]' '.results[26]=.results[25]'; do
    jq "$change" obs > changed
    refuse verify changed "$code"
done
echo "Checked Core binding plan and verifier with twelve refusals."
