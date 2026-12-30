#!/bin/sh
# Compare every name and declaration against the original generators.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    checker=$work/target/debug/write_traces
else
    checker=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
for mode in project paths selectors; do
    jq -acn --slurpfile terms "$here/terms.jsonl" --arg mode "$mode" \
        -f "$here/fixture.jq" >"./$mode"
done
cp project contracts
jq -acs . "$here/terms.jsonl" >terms
jq -ac 'map([.,([..|arrays|select(.[0]=="field")]|unique)])' terms >symbolic
while read -r mode expected; do
    if [ "$mode" = writes ]; then
        jq -ac '[(.[:274] | map(.[0])),[["final",1,[[1,0],[1,1]]],["final",2,[[3,0],[3,1],[2,2]]],["fp16"]]]' project.out >writes
    fi
    "$checker" "$mode" "$mode" >"$mode.out"
    if [ "$(shasum -a 256 "$mode.out" | cut -d' ' -f1)" != "$expected" ]; then
        echo "different $mode output" >&2
        exit 1
    fi
done < "$here/reference.sha256"
reject() {
    if "$checker" "$1" changed >out 2>error || [ -s out ]; then
        echo "accepted invalid $1" >&2
        exit 1
    fi
    grep -qx 'invalid conditional write or selector table' error
}
while read -r input; do
    printf '%s\n' "$input" >changed
    reject project
done < "$here/rejected.jsonl"
while read -r mode edit; do
    jq -ac "$edit" "$mode" >changed
    reject "$mode"
done <<'EDITS'
writes .[1][0][0]="changed"
writes .[0][0][2][1]=["reply","x",["num",0],["num",0],["num",0],["num",0],["num",0],["num",0]]
paths .[0][0][0][1][0]="unknown"
selectors .[1:]
selectors .[0][0]="SVL"
selectors .[-1]=.[0]
EDITS
echo "Matched 3,386 histories, 274 traces, 3,909 decoder paths and 1,769 selectors. Rejected 13 mutations."

# Reuse the same postorder numbering as the archived table. The earlier
# independent generator supplies both the product and Lean source digests.
jq -cnf "$here/ranges.jq" > population
jq -c '[.[0],[]]' population > histories
"$checker" writes histories > definitions
head -n 1 definitions > keys
jq -cs '.[0]+[.[1]]' population keys > ranges
"$checker" ranges ranges > generated
head -n 1 generated | jq -cS . > products
tail -n +2 generated > lemmas
test "$(shasum -a 256 products | cut -d' ' -f1)" = cb92df74a39228116f6ac13e3b8a10ebfc6348893e299aa791e40d1f4c801664
test "$(shasum -a 256 lemmas | cut -d' ' -f1)" = d5e52bdeba0b0cca0fc6b0f8136541ee8a36b868958f958a18ab74ca3c00e16e
while read -r edit; do
    jq -c "$edit" ranges > changed
    reject ranges
done < "$here/range-edits.txt"
printf '%s\n' '["mpz_mul_2exp(*rop, op1, mpz_get_ui(op2));",["shl_int(x);","shl_int(y);","shl_int(z);"]]' > c
"$checker" range-source c > checked
grep -qx ok checked
for edit in '.[0]="shift"' '.[1][1]="x << 2"' '.[1]|=.[1:]'; do
    jq -c "$edit" c > changed
    reject range-source
done
echo "Matched 4,840 integer alternatives, 93 lemmas and three signed shifts. Rejected 17 mutations."
# The source reader must stop at the assignment that consumes each
# selector. Exercise an alias, a stale wback and four scale comparisons.
for mode in consumers prefixes; do
    jq -nc --arg mode "$mode" -f "$here/consumers.jq" > "$mode"
    "$checker" "$mode" "$mode" > "$mode.out"
done
jq -e '.==[[["sel",0,2,17,["result","term"]],["sel",1,2,24,["result"]]]]' consumers.out >/dev/null
jq -e '.==[[4,2],[2,1],[10,1]]' prefixes.out >/dev/null
for e in '.[0][2].term=["id","result"]' '.[0][3].sel|=.[1:]' '.[0][2].term=null'; do
    jq -c "$e" consumers >changed
    reject consumers
done
for e in '.[0][3]=[]' '.[1][3][0][2]=14' '.[1][5][1]=6' '.[2][4][3]=""'; do
    jq -c "$e" prefixes >changed
    reject prefixes
done
jq -c --arg mode inventory -f "$here/consumers.jq" project.out > inventory
"$checker" inventory inventory > inventory.out
test "$(shasum -a 256 inventory.out | cut -d' ' -f1)" = 08f8d3923fbd4734db273110871e4fb028590606ff5281ecda4410a690209038
for e in '.[0][2]=-1' '.[0][5]=[]' '.[0][5][0][0][0][1]="true"'; do
    jq -c "$e" inventory >changed
    reject inventory
done
echo 'Matched local reads, prefixes, 2,810 direct and 576 local bindings. Rejected ten edits.'

printf '%s\n' 'function HaveFP16Ext() = true' > fp16
"$checker" feature fp16 > checked
sed 's/true/false/' fp16 > changed
reject feature
printf 'void UNDEFINED(lbits)(lbits *rop, const sail_int len)\n{\n  zeros(rop, len);\n}\n' > runtime
"$checker" runtime runtime > checked
sed 's/zeros/ones/' runtime > changed
reject runtime
printf '%s\n' 'enum Constraint = {Constraint_NONE, Constraint_UNKNOWN}' > source
printf '%s\n' 'enum zConstraint { zConstraint_NONE, zConstraint_UNKNOWN };' > generated-c
"$checker" constraints source generated-c > names
jq -e '.==["Constraint_NONE","Constraint_UNKNOWN"]' names >/dev/null
sed 's/zConstraint_NONE/zConstraint_UNKNOWN/' generated-c > changed
if "$checker" constraints source changed > out 2>error || [ -s out ]; then exit 1; fi
grep -qx 'invalid conditional write or selector table' error
printf '%s\n' '[["Mode","zcbz31 = zMode_A; return zcbz31;","zMode_A"]]' > defaults
"$checker" defaults defaults > checked
jq -e '.=={"Mode":"zMode_A"}' checked >/dev/null
for e in '.[0][2]="zMode_B"' '.[0][1]|=sub("return zcbz31";"return zcbz32")'; do
    jq -c "$e" defaults >changed
    reject defaults
done
jq -nc '["if o1 == 0b1 then ReduceOp_FMINNUM else ReduceOp_FMAXNUM",
    "zo1 == UINT64_C(0b1) zReduceOp_FMINNUM goto finish_match_12; if (have_exception)"]' > edits
"$checker" edits edits > checked
jq -e 'length==6 and (.[2][2]|contains("then ReduceOp_FMAXNUM else ReduceOp_FMINNUM")) and
       (.[4][2]|contains("goto end_block_exception_0;"))' checked >/dev/null
jq '.[0]=""' edits > changed
reject edits
echo 'Checked the FP16 premise, runtime, enum defaults and control generation. Rejected six edits.'

if [ "${WRITE_CHECK_LEAN:-0}" = 1 ]; then
    export LEAN_PATH="$work" LEAN_NUM_THREADS=1
    tail -n +2 writes.out >ExecutionWritesRows.lean
    tail -n +2 selectors.out >InnerLengthRows.lean
    tail -n +2 paths.out >PathRows.lean
    for name in ExecutionOperands ExecutionWrites ExecutionWritesRows ScalarValues ScalarWords ScalarScan \
                InnerLengths InnerLengthRows InnerPaths PathRows; do
        if [ ! -f "$name.lean" ]; then cp "$here/../$name.lean" .; fi
        lean -j1 -s131072 -DwarningAsError=true -o "$name.olean" "$name.lean" >"$name.log" || {
            cat "$name.log" >&2
            exit 1
        }
        if grep -E 'sorryAx|ofReduceBool' "$name.log"; then exit 1; fi
        leanchecker "$name"
    done
    test "$(cat ./*.log | wc -l | tr -d ' ')" = 118
    echo "Checked 118 declarations across ten Lean modules"
fi
