#!/bin/sh
# Regression fixtures for the ordered operand packet.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/operand_replay
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
reject() {
    if "$bin" "$@" >out 2>err; then
        echo "accepted edited $1 inputs" >&2
        exit 1
    else
        status=$?
        [ "$status" = 1 ] && [ ! -s out ] || exit 1
    fi
}
fixture() {
    "$bin" "$1" "$here/$2.json" >raw
    jq -cS . raw >"$1"
    [ "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$3" ]
}

fixture orders calls 7b835d9f74c1466628e85d1a4c9e8567936fff771e5bdadc82ba616143fdd1c7
jq -e '.[0][0][3] | contains("zbar, zghz32, za, zb, zc, zghz31")' orders >/dev/null
jq -e '.[1] | map(.[2] | length) == [5,1,5,1]' orders >/dev/null
for edit in '.[0][1] |= sub("zghz31";"zother")' '.[1][2][0][0][0]="c"' '.[0][3]|=.[1:]'; do
    jq "$edit" "$here/calls.json" >bad
    reject orders bad
done
for i in 0 1 2; do
    jq -c ".[$i]" "$here/origins.json" >input
    "$bin" origin input >>identities
    echo >>identities
done
jq -se '.==["undefined_identity","alias_identity","expression"]' identities >/dev/null
for edit in '.[0]|.[1][0][3]=13' '.[0]|.[1][0][4]=[16]' '.[0]|.[2].zghz33[0]=[]' \
            '.[0]|.[2].zghz31[1][0][2]="zghz34"' '.[1]|.[2].zghz32[1][0][2]="zother"'; do
    jq "$edit" "$here/origins.json" >bad
    reject origin bad
    test -s err
done
echo 'C substitutions, alias and undefined identity, eight rejected edits'

fixture sample observed f2c372766364c1b589caf881840391afe2ffb29d9ee23f2cf345080a73c67444
reject audit "$here/observed.json"
for edit in '.[1][2][0][4].same_values=false' '.[2][2][0][3]|=.[1:]' \
            '.[1][0]=.[0][0]' '.[1][1][0][0][4]=null' '.[0][1][0][0][2]="missing"'; do
    jq "$edit" "$here/observed.json" >bad
    reject sample bad
done
fixture controls mutations 86e2cec0abe3600bae99f5fc2700978f3159613620cea3c262dca4bfb278712d
jq -e 'length==30 and ([.[]|select(.[0]=="allow")]|length)==1' controls >/dev/null
jq '.boundary[0] |= sub("undefined";"0")' "$here/mutations.json" >bad
reject controls bad
echo 'producer graphs, local bindings, exchange outcomes and 30 generated edits'

# The packet check uses the actual generated rows. This small fixture
# supplies the independently known sequence of 75 printed row theorems.
cp "$here/../ExecutionOperands.lean" .
awk 'BEGIN {for(i=0;i<73;i++) print "#print axioms group" i "_closed"
            print "#print axioms all_calls\n#print axioms complete_call"}' >rows
jq -cn --rawfile a ExecutionOperands.lean --rawfile b rows '{ExecutionOperands:$a,ExecutionRows:$b}' >files
jq -c '.[0]' "$here/lean.json" >logs
test "$("$bin" verify files logs)" = 96
for edit in 'del(.ExecutionRows)' '.ExecutionRows |= sub("propext";"sorryAx")' \
            '.ExecutionOperands |= sub("packed";"wrong")' '.ExecutionRows += "extra\n"'; do
    jq "$edit" logs >bad
    reject verify files bad
done
"$bin" false >claims
jq -cS '.[0]' claims >actual
jq -cS '.[1]' "$here/lean.json" >expected
cmp actual expected
jq -n '[range(8)|[1,"proposition is false"]]' >responses
test "$("$bin" diagnostics responses)" = 8
for edit in '.[0][0]=0' '.[7][1]="parse error"' '.[1:]'; do
    jq "$edit" responses >bad
    reject diagnostics bad
done
echo '96 axiom reports, eight false propositions and rejected log changes'

if [ -n "${OPERAND_LEAN_BIN:-}" ]; then
    export PATH="$OPERAND_LEAN_BIN:$PATH" LEAN_PATH=$work LEAN_NUM_THREADS=1
    lean --version | grep '^Lean (version 4\.30\.0,'
    lean -j1 -s131072 -DwarningAsError=true -o ExecutionOperands.olean ExecutionOperands.lean >observed 2>&1
    jq -j '.ExecutionOperands' logs >pinned
    cmp pinned observed
    leanchecker ExecutionOperands
    for i in 0 1 2 3 4 5 6 7; do
        jq -j ".[1][$i]" claims >False.lean
        if lean -j1 False.lean >message 2>&1; then exit 1; else rc=$?; fi
        jq -cn --argjson code "$rc" --rawfile log message '[$code,$log]' >>failures
    done
    jq -cs . failures >actual-failures
    test "$("$bin" diagnostics actual-failures)" = 8
    echo 'fresh Lean replay rejected all eight false claims'
fi
