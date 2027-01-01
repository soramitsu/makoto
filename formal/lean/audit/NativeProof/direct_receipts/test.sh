#!/usr/bin/env bash
# The checked release contains 1,165 direct graphs. Keep only the
# selected projection and original evidence for this fast reader test.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
f=$here/fixture
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-direct-input.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${DIRECT_RECEIPTS:-} ]]; then
    cp -R "$here"/{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    DIRECT_RECEIPTS=$work/target/debug/direct_receipts
fi
generate() {
    "$DIRECT_RECEIPTS" branch "$1" "$2" "$3" "$4" "$f/kernel" "$here/Branch.lean.in" "$5"
}
reject() {
    if generate "$@" "$work/refused" > "$work/out" 2> "$work/error"; then
        echo 'Accepted a changed direct graph or receipt' >&2
        exit 1
    fi
    [[ ! -s $work/out && ! -e $work/refused/SignedBranch.lean ]] || exit 1
    grep -q 'Direct graph, syntax, receipt or source row correspondence failed' "$work/error"
}
mkdir "$work/accepted" "$work/refused"
manifest=$f/manifest.json
evidence=$f/evidence
syntax=$f/syntax.json
graphs=$f/graphs.jsonl
generate "$manifest" "$evidence" "$syntax" "$graphs" "$work/accepted" > "$work/report"
(cd "$work/accepted" && shasum -a 256 -c "$f/expected.sha256")
grep -Fq "Ofuda sha256:$(shasum -a 256 "$manifest" | cut -d ' ' -f 1)" "$work/report"
for pattern in 's/"columns":\[0,1\]/"columns":[1,0]/' \
    's/false,true,true/true,true,true/' 's/"16","0","-1"/"15","0","-1"/' \
    's/"0","0","-1"/"0","0","1"/' 's/"-18"/"-018"/' 's/sha256:b58f/sha256:058f/'; do
    sed "$pattern" "$graphs" > "$work/edit"
    reject "$manifest" "$evidence" "$syntax" "$work/edit"
done
cat "$graphs" "$graphs" > "$work/duplicate"
reject "$manifest" "$evidence" "$syntax" "$work/duplicate"
sed 's/"x0_block","x0_n"/"x0_n","x0_block"/' "$syntax" > "$work/names"
reject "$manifest" "$evidence" "$work/names" "$graphs"
cp -R "$evidence" "$work/changed"
for file in "$work"/changed/*; do printf ' ' >> "$file"; done
reject "$manifest" "$work/changed" "$syntax" "$graphs"
echo 'Matched the signed branch module and rejected nine changed inputs.'

# Four signed fallback rows include a contradiction and a closed example
# with no binders. This tests the generator separately from the Lean gate.
c=$f/closure
plan() {
    "$DIRECT_RECEIPTS" plan "$c/manifest.json" "$c/evidence" "$c/syntax.json" "$1" "$2"
}
closure_modules() {
    "$DIRECT_RECEIPTS" "$1" "$c/manifest.json" "$c/evidence" "$c/syntax.json" "$c/records.jsonl" "$2" "$here"
}
mkdir "$work/closure" "$work/bad"
plan "$c/records.jsonl" "$work/closure"
"$DIRECT_RECEIPTS" edits "$c/syntax.json" "$work/closure/positions.json" "$c/changes.jsonl" "$work/closure"
for mode in quick widths; do
    dst=$work/$mode
    mkdir "$dst"
    cp "$work/closure/inventory.json" "$f/kernel" "$c"/*.derived "$dst/"
    closure_modules "$mode" "$dst" > "$work/report"
    (cd "$dst" && shasum -a 256 -c "$c/$mode.sha256")
    grep -q 'premises in 1 cases' "$work/report"
done
must_fail() {
    if "$@" > "$work/out" 2> "$work/error"; then
        echo 'Accepted an altered closure input' >&2
        exit 1
    fi
    [[ ! -s $work/out ]] || exit 1
    grep -q 'Direct graph, syntax, receipt or source row correspondence failed' "$work/error"
}
for pattern in 's/"columns":\[0,1\]/"columns":[1,0]/' \
    's/"included":\[true,true,true\]/"included":[true]/' \
    's/"roots":\[\[10,true\]/"roots":[[10,false]/' \
    's/\["not",0\]/["not",99]/' \
    's/\[1,false\]\]/[0,false]]/' \
    's/sha256:5624/sha256:0624/'; do
    sed "$pattern" "$c/records.jsonl" > "$work/edit"
    must_fail plan "$work/edit" "$work/bad"
done
sed '$d' "$c/changes.jsonl" > "$work/short"
must_fail "$DIRECT_RECEIPTS" edits "$c/syntax.json" "$work/closure/positions.json" "$work/short" "$work/bad"
cp "$work/closure/inventory.json" "$f/kernel" "$c"/*.derived "$work/bad/"
cp "$c/first-edit.derived" "$work/bad/selected-edits.derived"
must_fail closure_modules quick "$work/bad"
mkdir "$work/unchanged"
cp "$work/closure/inventory.json" "$f/kernel" "$work/unchanged/"
cp "$c/selected-edits.derived" "$work/unchanged/"
sed 's/"base":"[^"]*"/"base":"sha256:3af87a7f854b9596dbd6e201d726cca18d2c2e9ee290224d3a17b1c316f4867d"/' \
    "$c/first-edit.derived" > "$work/unchanged/first-edit.derived"
must_fail closure_modules widths "$work/unchanged"
echo 'Matched both closure proof modes and rejected nine changed inputs.'

# Two direct graphs and a third receipt from a different lowering must
# retain every byte after the distinct leading base members.
t=$f/transfer
transfer_pair() {
    "$DIRECT_RECEIPTS" transfer "$t/before.json" "$t/before.evidence" "$1" "$2" \
        "$t/before.jsonl" "$3" "$here/SignedBase.lean.in" "$4"
}
mkdir "$work/base" "$work/no-transfer"
transfer_pair "$t/after.json" "$t/after.evidence" "$t/after.jsonl" "$work/base" > "$work/report"
(cd "$work/base" && shasum -a 256 -c "$t/expected.sha256")
grep -q '3 ordered source identities.*2 identical direct graphs, 1 canonical fallbacks' "$work/report"
must_fail transfer_pair "$t/before.json" "$t/before.evidence" "$t/before.jsonl" "$work/no-transfer"
for pattern in 's/sha256:c4c9/sha256:d4c9/' 's/"assumptions":\[\]/"assumptions":[1]/' \
    's/"Kamotsu.toml"/"other"/' 's/"class":"spec_wf"/"class":"other"/' 's/sha256:56abb/sha256:06abb/'; do
    sed "$pattern" "$t/after.json" > "$work/edit"
    must_fail transfer_pair "$work/edit" "$t/after.evidence" "$t/after.jsonl" "$work/no-transfer"
done
for pattern in 's/"-1","0","0"/"0","0","0"/' 's/\[1,false\]/[1,true]/' \
    's/sha256:c315/sha256:0315/' '$d'; do
    sed "$pattern" "$t/after.jsonl" > "$work/edit"
    must_fail transfer_pair "$t/after.json" "$t/after.evidence" "$work/edit" "$work/no-transfer"
done
cp -R "$t/after.evidence" "$work/appended"
for file in "$work"/appended/*; do printf ' ' >> "$file"; done
must_fail transfer_pair "$t/after.json" "$work/appended" "$t/after.jsonl" "$work/no-transfer"
[[ ! -e $work/no-transfer/SignedBase.lean ]] || exit 1
echo 'Matched both base prefixes and rejected eleven changed transfers.'

# Cover the denied claim, signed premises, an implicit length row, a
# multiplier other than one and a sequence-update premise.
r=$f/rows
rows() {
    "$DIRECT_RECEIPTS" "$1" "$r/manifest.json" "$r/evidence" "$2" "$3" "$4" "$here"
}
for mode in pair sum; do
    mkdir "$work/$mode"
    rows "$mode" "$r/syntax.json" "$r/records.jsonl" "$work/$mode" > "$work/report"
    (cd "$work/$mode" && shasum -a 256 -c "$r/$mode.sha256")
done
mkdir "$work/unsupported"
for pattern in '1s/"columns":\[0\]/"columns":[1]/' \
    '1s/\[3,false\]/[3,true]/' '1s/\[3,false\]/[4,false]/' \
    '1s/\["0","-1"\],//1' '1s/\["0","-1"\]/["1","-1"]/' \
    '1s/sha256:dfde/sha256:afde/' '1d'; do
    sed "$pattern" "$r/records.jsonl" > "$work/edit"
    must_fail rows pair "$r/syntax.json" "$work/edit" "$work/unsupported"
done
sed '2s/false\]\]}/true]]}/' "$r/records.jsonl" > "$work/edit"
must_fail rows sum "$r/syntax.json" "$work/edit" "$work/unsupported"
[[ ! -e $work/unsupported/inventory.json ]] || exit 1
echo 'Matched paired and weighted source proofs and refused eight unsupported edits.'
