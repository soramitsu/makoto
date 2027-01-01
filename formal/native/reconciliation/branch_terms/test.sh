#!/bin/sh
# Check raw symbolic paths without the correspondence archive or a solver.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin=$tmp/branch_terms
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
rejected=0
reject() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    rejected=$((rejected + 1))
}
expr=$here/fixtures/expressions.json
traces=$here/fixtures/features.json
# Blank source bodies suffice to recover the job signatures. The separately
# checked observer captures below came from the operand_checks examples.
printf '%s\n' '[[4,[129,64],[["",""],["",""],["",""],["",""]]],[5,[130,0,30,0,0,1],[["",""],["",""],["",""],["",""]]]]' >probes
"$bin" mini probes >jobs
"$bin" examples "$expr" jobs "$traces" >controls
test "$(shasum -a 256 controls | cut -c1-64)" = 2fc2a2285a3e8fb7c1c1cb9f881b3998b88619bce8478f6712070882e380968c
# Preserve the original decoded transcript pin as well.
test "$(jq -jc . controls | shasum -a 256 | cut -c1-64)" = 7d2e2a912d0b8033ecda4d5f41cf699c45c2dd76167dba98e9d436a706301265

# Check both call templates against the independent effect_terms
# observations. A cycle or altered sharing cannot become a slot.
for i in 0 1; do
    jq -c ".[1][$((4*i))][0][2]" "$traces" >dag
    jq -jc ".[$i]" "$here/fixtures/templates.json" >want
    "$bin" template dag >got
    cmp got want
done
jq '.[2][0][1][1][5]=[1]' dag >bad
reject template bad
jq '.[2][0][1][3][0]=0' dag >bad
reject template bad
jq '.[2][0][1][1][4]=[61]' dag >bad
reject template bad

# A forged ordinary reply or a missing enabled profile fails before
# publication. A changed active argument yields a different transcript.
sed 's/"reply_0"/"reply_1"/g' "$traces" >bad
reject examples "$expr" jobs bad
sed 's/"record","PRET"/"record","PRETAA"/g' "$traces" >bad
"$bin" examples "$expr" jobs bad >changed
if cmp -s changed controls; then echo 'unchanged GCS result' >&2; exit 1; fi
sed 's/"el"/"other"/g' "$traces" >bad
"$bin" examples "$expr" jobs bad >changed
if cmp -s changed controls; then echo 'unchanged EL result' >&2; exit 1; fi
printf '%s\n' '[]' >empty
reject examples "$expr" jobs empty
reject examples empty jobs "$traces"
reject examples "$expr" empty "$traces"
reject mini empty
reject observed empty empty
reject fresh empty empty
reject live empty empty
reject pairs empty empty
reject template empty
reject programs empty empty
reject probes empty empty
reject project empty empty
reject sail empty

# The two readers see distinct type resets and address-mask spellings.
printf '%s\n' '[[[],[["X_read",30,64],["BTypeNext",["zero_extend",[62],["bv",2,0]]],["BranchTo",["var",64,"reply_0"],130,false]],[]]]' >ret
test "$("$bin" sail ret)" = '.ret 30 64 0'
reject c ret
for edit in 's/"reply_0"/"pc"/' 's/\[62\]/[61]/' 's/"bv",2,0/"bv",2,4/' \
            's/"X_read",30/"X_read",32/' 's/,false/,0/' 's/130/true/' \
            's/"X_read",30/"X_read",true/' 's/"BTypeNext"/"Other"/'; do
    sed "$edit" ret >bad
    reject sail bad
done
printf '%s\n' '[[[],[["BranchTo",["bvand",["bvadd",["var",64,"pc"],["bv",64,18446744073709551612]],["bv",64,18446744073709551615]],128,false]],[]]]' >jump
test "$("$bin" c jump)" = '.jump ⟨18446744073709551612, true⟩'
reject sail jump
for edit in 's/1615/1614/' 's/1615/1616/' 's/"bvadd"/"bvsub"/' 's/"pc"/"other"/' 's/"bv",64/"bv",32/'; do
    sed "$edit" jump >bad
    reject c bad
done
echo "Checked two event templates, 12 expression and eight GCS observations, two altered transcripts and $rejected refusals."

# A separate, synthetic schedule reaches every request class. No Arm
# source is distributed here. Authenticate both supplied model files
# before issuing any jobs or testing mutation rejections.
if [ -n "${MAKOTO_TEST_SAIL_SOURCE:-}" ] && [ -n "${MAKOTO_TEST_SAIL_SNAPSHOT:-}" ]; then
    snap=${SAIL_SNAPSHOT:-}
    if [ -z "$snap" ]; then
        snap=$tmp/sail_snapshot
        sh "$here/../../toolchain.sh" "$MAKOTO_DRIVER" "$here/../sail_snapshot" "$snap"
    fi
    schedule=$here/fixtures/schedule.json
    "$snap" snapshot "$MAKOTO_TEST_SAIL_SNAPSHOT" "$tmp"
    gzip -dc armv9.c.gz >model
    "$snap" model model "$tmp"
    "$bin" pairs "$MAKOTO_TEST_SAIL_SOURCE" armv9.c >binding
    "$bin" fresh "$schedule" binding >requests
    evaluator=${BODY_EXECUTION:-}
    if [ -z "$evaluator" ]; then
        mkdir evaluator
        cp -R "$here/../body_execution/src" "$here/../body_execution/Kamotsu.toml" evaluator/
        "${KAMOTSU:-kamotsu}" --package "$tmp/evaluator" build >&2
        evaluator=$tmp/evaluator/target/debug/body_execution
    fi
    sh "$here/../body_execution/run.sh" "$evaluator" states requests >states
    "$bin" project "$schedule" states >report
    jq -acS '.[0]' report >modules
    jq -acS '.[1] | del(.z3)' report >metadata
    test "$(shasum -a 256 modules | cut -c1-64)" = 2621aef526b7ec7c6bbdaf66093d3a42c179066119c6dacf2d0ea35dbab5c667
    test "$(shasum -a 256 metadata | cut -c1-64)" = 730d584fd02eb0daefe6e10ca4cad048b98aaae40f37f379db53891f0ea598bd
    jq -e '.[0] as $version | $version != "" and ($version == $report[0][1].z3)' \
        --slurpfile report report states >/dev/null
    jq '.requests |= .[1:]' "$schedule" >changed
    reject fresh changed binding
    sed 's/function /function  /' binding >changed
    reject fresh "$schedule" changed
    sed 's/"record","PRET"/"record","PRETAA"/g' states >changed
    reject project "$schedule" changed
    # Drop the exact independently observed refusal for the last edit.
    sed 's/different X_set argument/other reason/' states >changed
    reject project "$schedule" changed
    echo 'Checked 116 synthetic sites, 111 requests, 196 paths per side and 35 edits.'
fi
