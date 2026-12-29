#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/scalar_forms
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
match() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
reject() {
    if "$checker" "$@" > got 2> err || [ -s got ]; then
        echo "accepted changed $1" >&2
        exit 1
    fi
    grep -qx 'invalid scalar forms' err
}

jq -cnf "$here/corpus.jq" > catalog
"$checker" catalog catalog > output
head -n 1 output | jq -cS . > tables
tail -n +2 output > ScalarCorpus.lean
match tables 38cd5e39aa902881e5e8dbcad100e21a4b98246af68b6c6f8131b42a0bc35e27
match ScalarCorpus.lean d5ae985619c660f7c7ef381121ec4195fb68fc667d454ba4c404a93c11f49b19
jq -c '.[1].forms' tables > render
"$checker" render render > direct
cmp direct ScalarCorpus.lean
while read -r mode edit; do
    jq -c "$edit" "$mode" > changed
    reject "$mode" changed
done < "$here/edits.txt"
echo 'Matched 2,666 positions, 201 forms, 576 selectors, 23 initial choices and 40 gate sites. Rejected 46 changes.'

# Compare both C token inputs and each changed body with those requested by
# the original reader. The packet replay independently checks token mappings.
templates=$here/guards.json
jq -c '.[]+[true]' "$here/throws.json" > branches
while IFS= read -r branch; do
    printf '%s\n' "$branch" > guard
    "$checker" guard guard "$templates" >> results
done < branches
jq -csS . results > comparisons
match comparisons 9f0d396e0852d74de498705dc171b71f94588faf54860c7189577124684ccd71
while IFS= read -r edit; do
    jq -c "$edit" guard > changed
    reject guard changed "$templates"
done <<'EDITS'
.[0]="immh"
.[1]|=sub("size > 3";"size > 4")
.[1]|=sub("LowestSetBit";"HighestSetBit")
.[1]|=sub("Error_Undefined";"Error_See")
.[2]|=sub("src/instrs64";"src/not_arm")
.[2]|=sub("123.4";"unknown")
.[2]|=sub("goto end_block_exception_1";"goto end_block_exception_2")
.[2]|=sub("zLowestSetBit";"zHighestSetBit")
EDITS

jq -cf "$here/helpers.jq" "$templates" > specimen
jq -jr '.[0]' specimen > sail
jq -jr '.[1]' specimen > model
jq -c '.[2]' specimen > spans
"$checker" helpers sail model spans "$templates" > pairs
jq -cS . pairs > normalized
match normalized 28997fea038a471964261e352feedf7f802c89cb78575da2101ca42bde8f095e
for edit in 's/let lst_64b /let missing /' 's/InstrSet_T32/InstrSet_A64/' 's/negate(1)/1/'; do
    sed "$edit" sail > changed
    reject helpers changed model spans "$templates"
done
for edit in 's/zMemOp_LOAD/zMemOp_STORE/' 's/64 - 4/64 - 2/' 's/uint64_t zlst_64b;/int64_t zlst_64b;/'; do
    sed "$edit" model > changed
    reject helpers sail changed spans "$templates"
done
jq 'del(.zLowestSetBit)' spans > changed
reject helpers sail model changed "$templates"
echo 'Matched five throwing branches, four constants and four scalar helpers. Rejected 15 changes.'

if [ "${SCALAR_CHECK_LEAN:-0}" = 1 ]; then
    export LEAN_PATH="$tmp" LEAN_NUM_THREADS=1
    for name in ExecutionOperands ScalarValues ScalarWords ScalarScan ScalarChecked ScalarCorpus; do
        if [ "$name" != ScalarCorpus ]; then cp "$here/../$name.lean" .; fi
        lean -j1 -s131072 -DwarningAsError=true -o "$name.olean" "$name.lean" > "$name.log" || {
            cat "$name.log" >&2
            exit 1
        }
        if grep -E 'sorryAx|ofReduceBool' "$name.log"; then exit 1; fi
        leanchecker "$name"
    done
    test "$(cat ./*.log | wc -l | tr -d ' ')" = 66
    echo 'Checked 66 declarations across six modules.'
fi
