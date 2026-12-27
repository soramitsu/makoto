#!/bin/sh
# One history-dependent case, a single counterexample, and two distinct
# probes for another edit. Declaration and mutation order both matter.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/s1-cases.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build
cd "$tmp"
cat > valid <<'JSON'
[{"family":"Blend","sizes":[4,8],"guarded":["Left"],
  "cases":[["Left",[["Step",null,null],["Cut",2,2]]]]}]
JSON
cat > expected <<'JSON'
[{"roots":{"p0":4,"p1":8},"MODULES":["ObservedBlendLeft"],"NAMES":["Blend.Cases.Left.source","Blend.Cases.Left.matched","Blend.Cases.Left.valid","Blend.Cases.Left.correct","Blend.Cases.Left.requires_history"],"CONTROLS":["Blend.Cases.Left.Step.false_row","Blend.Cases.Left.Step.rejected","Blend.Cases.Left.Cut.Probe1.false_row","Blend.Cases.Left.Cut.Probe1.rejected","Blend.Cases.Left.Cut.Probe2.false_row","Blend.Cases.Left.Cut.Probe2.rejected"]}]
JSON
target/debug/case_plan valid > plan
diff -u expected plan
for edit in 's/2,2/2,1/' 's/2,2/0,0/' 's/null,null/null,1/' 's/4,8/4,-8/' \
    's/Blend/Bl.end/' 's/"guarded":\["Left"\]/"guarded":["Wrong"]/'; do
    sed "$edit" valid > bad
    if cmp -s valid bad; then exit 1; fi
    if target/debug/case_plan bad > out 2> err || ! grep -q 'invalid S1 fixture' err; then
        echo "Expected fixture rejection for $edit" >&2
        exit 1
    fi
done

# A full batch supplies the actual probes. An explicit one-element list
# must still introduce Probe1. The singular string form stays unscoped.
cat > full <<'JSON'
[{"family":"Chain","sizes":[4,5,6],
  "cases":[["One",["source","shape"],1,"core",
    [["Step","edit","shape",[1],"goal",{},{},[],true],
     ["Cut","edit","shape",[1],["goal"],[{}],{},[],true]]]]}]
JSON
cat > expected <<'JSON'
[{"roots":{"p":4,"q":5,"r":6},"MODULES":["ObservedChainOne"],"NAMES":["Chain.Cases.One.source","Chain.Cases.One.matched","Chain.Cases.One.valid","Chain.Cases.One.correct"],"CONTROLS":["Chain.Cases.One.Step.false_row","Chain.Cases.One.Step.rejected","Chain.Cases.One.Cut.Probe1.false_row","Chain.Cases.One.Cut.Probe1.rejected"]}]
JSON
target/debug/case_plan full > plan
diff -u expected plan
for edit in 's/4,5,6/4,5/' 's/\["goal"\]/[]/' 's/\[{}\]/[]/' 's/\[{}\]/[{},{}]/' \
    's/\[{}\]/[0]/' 's/"goal",{}/"goal",[]/' 's/{},\[\],true/{},[]/'; do
    sed "$edit" full > bad
    if cmp -s full bad || target/debug/case_plan bad > out 2> err || ! grep -q 'invalid S1 fixture' err; then
        echo "Expected full batch rejection for $edit" >&2
        exit 1
    fi
done
echo "S1 case plan and rejection controls passed"
