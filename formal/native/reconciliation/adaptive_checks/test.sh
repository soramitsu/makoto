#!/bin/sh
# Replay the small Z3 translator output and CPU observations without a solver.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin="$dir/adaptive_checks"
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin"
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

cd "$dir"
reject() {
    if "$bin" check "$2" "$3" >out 2>error; then
        echo 'accepted altered adaptive observation' >&2
        exit 1
    fi
    test ! -s out
    grep -Fxq "$1" error
}

"$bin" requests >requests
test "$(digest requests)" = 90ba3590f2c28bd09bb3adcc9c0c5ddf606369c511fe21a67f4899719824bac6
data=$here/circuit.json
events=$here/observed.json
"$bin" check "$events" "$data" >out
test "$(cat out)" = '{"gate_assignments":64,"word_pairs":256,"word_outputs":20,"selector_changes":4,"wsp_masks":31}'

# A bad literal must still fail in a clause whose first term is true.
# Also change a signed gate, an output, and the declared variable count.
bad='incorrect adaptive circuit'
for edit in 's/\[1\],\[2,6,-10\]/[1,111],[2,6,-10]/' 's/\[-2,-4\],\[-3,-4\]/[2,-4],[-3,-4]/' \
            's/\[10,13,18,23\]/[-10,13,18,23]/' 's/"count":110/"count":111/'; do
    sed "$edit" "$data" >altered
    reject "$bad" "$events" altered
done

# Compare exact compact observations. sed can add a newline at EOF.
for edit in 's/\[true,-1\]/[true,0]/' 's/unsupported WSP destination/accepted/' \
            's/\[6,false,true,0\]/[6,true,true,0]/' 's/different vector count/accepted/'; do
    sed "$edit" "$events" | tr -d '\n' >altered
    reject 'unexpected adaptive checker observation' altered "$data"
done
echo 'Checked 64 gate assignments, 256 word pairs and 73 observations.'

if command -v jq >/dev/null; then
    # Replay the original symbolic CPU's packed operations. Each output
    # is pinned to the independent reader or to its original Lean source.
    gzip -dc "$here/selector.json.gz" >fixture
    jq -cSj '.selector' fixture >fn
    jq -cSj '.cpu' fixture >graph
    template=$here/AdaptiveSelectorRelease.lean.in
    refuse() {
        if "$bin" "$@" >out 2>error || [ -s out ]; then
            echo "unexpected selector output for $*" >&2
            exit 1
        fi
    }
    "$bin" selector fn >program
    test "$(digest program)" = c3ba131df1b147f6ebf0f2b02aac91a2e182001d0445383e5e8b19b197894ae7
    "$bin" selector-controls fn >cases
    test "$(digest cases)" = 83ae12be4dccacd81218f518c2ff12cad8807e5840de18645503945318f41e8e
    "$bin" reduction graph >tree
    test "$(digest tree)" = 99fe63dfb2c4ac358c586d1f9a0a056131a268dc6e1cf62f80acb9b4733826d1
    for mode in selector-release selector-proof; do
        "$bin" "$mode" fn graph "$template" >proof
        jq -j '.[0]' proof >AdaptiveSelectorRelease.lean
        case "$mode" in
            selector-release) hash=88078bd1be2b4639682f4e2ff063d857cfa30983b1bc67ab7fa029f322ae40ae ;;
            selector-proof) hash=77885247c86c90b4b2bc2fd544f9da76a9bce6ae2817b02c749066533405329b ;;
        esac
        test "$(digest AdaptiveSelectorRelease.lean)" = "$hash"
        jq -j '.[1]' proof >text
        cmp program text
        jq -j '.[2]' proof >text
        cmp tree text
    done
    jq -c '.[3]' proof >names
    jq -c 'keys_unsorted' cases >wanted
    cmp names wanted
    for edit in '.params[0].mode="Value"' '.locals[3].mutable=false' '.body[0].kind.Let.dst=0' \
        '.body[1].kind.Let.rv.Binary.op="Le"' '.body[2].kind.If.else_block=[.body[0]]' \
        '.body[5].kind.While.cond.Copy=17' '.body[6].kind.Let.rv.Binary.rhs.Const.Int.value="096"'; do
        jq -cS "$edit" fn >change
        refuse selector change
    done
    for edit in '.[0][2]=20' '.[-1][0]=6' '.[-1][3]=.[-1][2]' '.[-1][2]=length' \
        '.[-2][3]=1' 'map(if .[0]==1 and .[1]==64 then .[2]=0 else . end)'; do
        jq -c "$edit" graph >change
        refuse reduction change
    done
    for length in 989 1001 1008; do
        dd if=/dev/zero of=body bs=4 count="$length" 2>/dev/null
        "$bin" selector-layout body >layout
        case "$length" in
            989) expected='[74,171,749,799]' ;;
            1001) expected='[75,177,756,814]' ;;
            1008) expected='[74,177,756,813]' ;;
        esac
        jq -e --argjson expected "$expected" '.[0]==$expected and
            .[1]==[["sample gate",$expected[0],1],["sample threshold",$expected[2],1024],
                   ["different vector count",($expected[2]-3),32]]' layout >/dev/null
    done
    refuse selector-layout fn
    for schedule in residual leading collected; do
        case "$schedule" in
            residual) expected=867f0ea356843892891dd58f648d3d949a6b57b9970d60743aae0921e62dd8a8 ;;
            leading) expected=00281c06041598e1fb7d16f3402e26326df35fa425a1b04d04cf8f0d57d410e8 ;;
            collected) expected=ac6c3ddbabaf37a5cadb9814f58c0c761eb6e724d7b7e88cc0406b4614f0ae37 ;;
        esac
        jq -cS --arg name "$schedule" '.selector as $fn | .rows | map_values([$fn,.]) |
            .[$name]=.residual' fixture >batch
        "$bin" selector-batch "$schedule" batch >result
        test "$(digest result)" = "$expected"
        jq -j '.[0]' result >AdaptiveBatchIdentity.lean
        test "$(digest AdaptiveBatchIdentity.lean)" = 6b899a4e80f7d9e08d530e0307ed22f7177b1fd5f153cab17aa3357422fd990d
    done
    jq -cS '.collected[1].PAY="False"' batch >change
    refuse selector-batch collected change
    grep -Fxq 'reconciliation collected row terms changed' error
    jq -cS '.adaptive[0].body[6].kind.Let.rv.Binary.rhs.Const.Int.value="95"' batch >change
    refuse selector-batch collected change
    grep -Fxq 'selectors differ' error
    refuse selector-batch residual batch

    compiler=${MAKOTOC:-makotoc}
    if command -v "$compiler" >/dev/null; then
        mkdir -p sample/src
        cp "$here/Kamotsu.toml" sample/
        printf 'mod reconciliation;\nfn main() -> u8 { 0 }\n' >sample/src/main.mkt
        source_file=$here/../../../../crates/makoto-cgen/benchmarks/reconciliation/adaptive.mkt
        sed -n '/^fn mixed_kinds(/,/^}/p' "$source_file" >sample/src/reconciliation.mkt
        "$compiler" emit-core sample >sample.raw
        jq -cS '.fns[] | select(.name.name=="mixed_kinds")' sample.raw >compiled
        "$bin" selector compiled >text
        cmp text program
        "$bin" selector-controls compiled >text
        cmp text cases
    fi
    echo 'Matched seven selector edits, 256 adjacent pairs and all three load schedules.'

    if [ "${CHECK_LEAN:-0}" = 1 ]; then
        export LEAN_PATH=$PWD
        cp "$here/../AdaptiveSelector.lean" "$here/../AdaptiveSelectorTree.lean" .
        for module in AdaptiveSelector AdaptiveSelectorTree AdaptiveSelectorRelease AdaptiveBatchIdentity; do
            lean -j1 -s65536 -o "$module.olean" "$module.lean"
            leanchecker "$module"
        done
    fi
fi
