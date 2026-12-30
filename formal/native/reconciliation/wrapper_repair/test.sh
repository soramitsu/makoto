#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/wrapper_repair
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
f=$here/fixtures
plan=$here/plan.json
suffix=$here/corrected.lean.in
refuse() {
    rc=0
    "$bin" "$@" >partial 2>log || rc=$?
    test "$rc" = 1
    test ! -s partial
    grep -qx 'invalid wrapper correction' log
}

# Keep the anchors in one place. The digest fixes their exact bytes.
body() {
    jq -jr --argjson exc "$1" --argjson pc "$2" \
        '"start\n",.edits[0][$exc],"\nother\n",.edits[1][$pc],"\nend\n"' "$plan"
}
body 0 0 >before
body 1 1 >after
body 1 0 >rethrow
body 0 1 >width
for mode in both rethrow width; do
    "$bin" "$mode" "$plan" before >out
    if test "$mode" = both; then cmp out after; else cmp out "$mode"; fi
done
cat before before >twice
sed 's/try_154099/try_0/' before >missing
sed 's/INT64_C(4)/INT64_C(3)/' before >wrong
for input in twice missing wrong after; do
    refuse both "$plan" "$input"
done
refuse emission "$plan" before 0 2
refuse emission "$plan" before 1 0
refuse emission "$plan" before 0 1000000
refuse emission "$plan" before 0 "$(wc -c <before | tr -d ' ')"
{ cat "$plan"; echo; } >bad
refuse both bad before

# Compare the exposed Sail tree against the complete corrected graph.
"$bin" corrected "$plan" "$f/source.json" "$f/fixed.json" "$suffix" >proof.lean
test "$(shasum -a 256 proof.lean | cut -d' ' -f1)" = \
    393f0d82a59a03290e8ce81e921be19b222721d851eeeaf25b96672b6fe06ace
refuse rollback "$plan" "$f/source.json" "$f/fixed.json" "$suffix"
refuse corrected "$plan" "$f/source.json" "$f/source.json" "$suffix"
sed 's/4098/4100/' "$suffix" >bad
refuse corrected "$plan" "$f/source.json" "$f/fixed.json" bad
for change in '.nodes[38][2][2][1]=4' '.nodes[40][2]=39' '.nodes[2][4]=0' \
    '.nodes[3][3]=3' '.nodes[3][3]=550' '.nodes[3][1]="bad\"name"' \
    '.nodes[1]=["throw"]' 'del(.roots.step_model)' '.roots.step_model=1' \
    '.roots.step_model=4.5' '.roots.extra=0' '.nodes[4][1]=-1'; do
    jq "$change" "$f/fixed.json" >bad
    refuse corrected "$plan" "$f/source.json" bad "$suffix"
done
# A rollback must change the target and leave the other thirteen roots intact.
jq '.nodes[38][2][2][1]=4' "$f/fixed.json" >bad
"$bin" rollback "$plan" "$f/source.json" bad "$suffix" >partial
grep -Fq 'def n38 : Tree := .write .pc (.add64 (.reg .pc) (.lit 4))' partial
jq '.roots.step_model=1' bad >two
refuse rollback "$plan" "$f/source.json" two "$suffix"
echo 'Checked both edits, all fourteen procedure trees and rollback controls.'
