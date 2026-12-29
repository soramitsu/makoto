#!/bin/sh
# Golden bytes generated independently by the original interpreters.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/delta_rows.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
checker=${1:-}
if [ -z "$checker" ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/delta_rows
fi
fixture=$here/program.json
edits=$here/edits.json
changes=$here/changes.json
variants=$here/variants.json
publish=$here/../DeltaPublish.lean.in
row=$here/../DeltaRow.lean.in
columns=$here/../DeltaColumns.lean.in
checked=$here/../DeltaChecked.lean.in
grouped=$here/../GroupedCore.lean.in

refuse() {
    if "$checker" "$@" > "$tmp/out" 2> "$tmp/err" || [ -s "$tmp/out" ]; then
        echo "unexpected success or output for $*" >&2
        exit 1
    fi
    grep -q 'invalid delta row projection' "$tmp/err"
}
"$checker" checked "$fixture" "$checked" "$grouped" > "$tmp/DeltaChecked.lean"
test "$(shasum -a 256 "$tmp/DeltaChecked.lean" | cut -d' ' -f1)" = 4cea55c5f52fe746f2119749b94e9374b111a8708ca8f2c79cd94289cfbb0df0
"$checker" checked-release "$fixture" "$fixture" "$checked" "$grouped" > "$tmp/out"
cmp "$tmp/DeltaChecked.lean" "$tmp/out"
"$checker" compare "$fixture" "$fixture" "$checked" "$grouped" > "$tmp/out"
cmp "$tmp/DeltaChecked.lean" "$tmp/out"

"$checker" room "$fixture" "$row" "$edits" > "$tmp/projection.json"
test "$(shasum -a 256 "$tmp/projection.json" | cut -d' ' -f1)" = 47f843be1de338720edfd91d7fb3340efa7382e417b4760ceba01bde5b7e6fa9
"$checker" columns "$fixture" "$columns" > "$tmp/columns.json"
test "$(shasum -a 256 "$tmp/columns.json" | cut -d' ' -f1)" = 21abb13e275c6f00b32c9e387ce09e58691e2cf7b67d2840691cb80f0858f97f
for edit in 's/"Index":43/"Index":45/' 's/"index":{"Copy":35}/"index":{"Copy":9}/' \
    's/"Fn":18/"Fn":6/' 's/"site":175,/"site":177,/' 's/"Mut":{"local":34/"Mut":{"local":0/'; do
    sed "$edit" "$fixture" > "$tmp/change"
    refuse columns "$tmp/change" "$columns"
done
refuse columns "$fixture" "$row"
# The typed reference comes from the original independent grammar.
"$checker" publish "$fixture" "$fixture" "$changes" "$publish" > "$tmp/publish.json"
test "$(shasum -a 256 "$tmp/publish.json" | cut -d' ' -f1)" = 2298135f196b556bf05b73deab0e005f55fd01f87714798a0b0d6aefa5f0e3a6
for edit in 's/"public":true/"public":false/' 's/"op":"Lt"/"op":"Le"/' \
    's/"site":49,/"site":50,/' 's/"mutable":true/"mutable":false/'; do
    sed "$edit" "$fixture" > "$tmp/change"
    refuse publish "$tmp/change" "$fixture" "$changes" "$publish"
done
sed 's/"checkedLow"/"guardLow"/' "$changes" > "$tmp/change"
refuse publish "$fixture" "$fixture" "$tmp/change" "$publish"
# Independently reconstruct the three adaptive caller fixtures when jq
# is available. Each output covers the body digest and 75 rejected edits.
if command -v jq >/dev/null; then
    for schedule in residual leading collected; do
        case "$schedule" in
            residual) digest=983537f3e73e75cdf83dd7aea0459f50a4b907f362f29d6af21c0005a969a86d ;;
            leading) digest=ed2ccb94e091f217c30c8c8ebce5f4abf8fd150bc57273d411059b5a679f6110 ;;
            collected) digest=0dd519a9ddbb1957deba0dc88842404d9e28ae897176649e0387a77dc78ba8a7 ;;
        esac
        jq -cS --slurpfile ref "$variants" --arg name "$schedule" '
            .fns[7] = (if $name == "residual" then $ref[0].residual else
                reduce $ref[0][$name][] as $edit ($ref[0].residual; setpath($edit[0];$edit[1])) end)
            | .fns[20].requires = .fns[18].requires
            | .fns[21].requires = .fns[18].requires
        ' "$fixture" > "$tmp/caller"
        "$checker" adaptive "$schedule" "$tmp/caller" "$fixture" "$fixture" "$changes" "$variants" > "$tmp/result"
        test "$(shasum -a 256 "$tmp/result" | cut -d' ' -f1)" = "$digest"
    done
    refuse adaptive leading "$tmp/caller" "$fixture" "$fixture" "$changes" "$variants"
    jq -cS '.fns[21].requires = []' "$tmp/caller" > "$tmp/change"
    refuse adaptive collected "$tmp/change" "$fixture" "$fixture" "$changes" "$variants"
    echo "Matched all three adaptive schedules and 225 changed caller checks."
fi
# Changing a supported byte operation must change the generated proof.
sed 's/"op":"Rem"/"op":"Div"/' "$fixture" > "$tmp/previous"
"$checker" checked "$tmp/previous" "$checked" "$grouped" > "$tmp/out"
if cmp -s "$tmp/DeltaChecked.lean" "$tmp/out"; then exit 1; fi
refuse checked-release "$tmp/previous" "$fixture" "$checked" "$grouped"
refuse compare "$fixture" "$tmp/previous" "$checked" "$grouped"
for edit in 's/"site":4,/"site":5,/' 's/stub0/record_batch/' \
    's/"op":"Rem"/"op":"Unknown"/' 's/"Fn":13/"Fn":16/' \
    's/"local":0,"mode"/"local":2,"mode"/' 's/"Int":"U64"/"Int":"U8"/'; do
    sed "$edit" "$fixture" > "$tmp/change"
    refuse checked "$tmp/change" "$checked" "$grouped"
done
sed 's/@ROW@/@ROW@@ROW@/' "$checked" > "$tmp/change"
refuse checked "$fixture" "$tmp/change" "$grouped"
refuse checked "$fixture" "$checked" "$row"
sed 's/"Add"/"AddWrap"/' "$edits" > "$tmp/change"
refuse room "$fixture" "$row" "$tmp/change"
sed 's/zeroCarry/checkedLow/' "$edits" > "$tmp/change"
refuse room "$fixture" "$row" "$tmp/change"
refuse room "$fixture" "$row" "$edits" extra
echo "Matched 484 typed sites, 147 checked, 103 room and 79 column projections, with 133 edits."

# Compile the original four helper bodies with small fixture contracts.
# The archived preconditions are checked separately by the adaptive mode.
compiler=${MAKOTOC:-makotoc}
if command -v jq >/dev/null && command -v "$compiler" >/dev/null; then
    sample=$tmp/fixture
    mkdir -p "$sample/src"
    cp "$here/Kamotsu.toml" "$sample/"
    printf 'mod reconciliation;\nfn main() -> u8 { 0 }\n' > "$sample/src/main.mkt"
    for name in adaptive valid-first payment-first residual; do
        mixed=$name
        regular=$name
        case "$name" in
            adaptive) digest=f9e22008c6699031b3e84b4866b7b123489416ecc1fc62d87ac675bd58201028 ;;
            valid-first)
                mixed=adaptive
                digest=9a595dad5cf0a8abf4ccb0f18811e153989286c0543b0d8a034d6cb26e423bc8 ;;
            payment-first) digest=f0865a48cd0c83e0d4ffa10f69f4963abc24996481528f6f0058e671c349f555 ;;
            residual)
                regular=payment-first
                digest=4f57d710395b36df222bc477801886ed04640994b9f5c90c51abf3ae0394c483 ;;
        esac
        cat "$here/fixtures/common.mkt" "$here/fixtures/mixed-$mixed.mkt" \
            "$here/fixtures/regular-$regular.mkt" > "$sample/src/reconciliation.mkt"
        "$compiler" emit-core "$sample" > "$tmp/raw"
        jq -cS . "$tmp/raw" > "$tmp/core"
        "$checker" adaptive-terms "$tmp/core" > "$tmp/$name"
        test "$(shasum -a 256 "$tmp/$name" | cut -d' ' -f1)" = "$digest"
    done
    jq -cS '.fns[21].body[0].kind.If.then_block[0].kind.Call.callee.Fn = 19' "$tmp/core" > "$tmp/change"
    refuse adaptive-terms "$tmp/change"
    jq -cS '.fns[18].body[0].kind.Let.rv.Binary.op = "Add"' "$tmp/core" > "$tmp/change"
    refuse adaptive-terms "$tmp/change"
    jq -csS '{adaptive:.[0],"valid-first":.[1],"payment-first":.[2],residual:.[3]}' \
        "$tmp/adaptive" "$tmp/valid-first" "$tmp/payment-first" "$tmp/residual" > "$tmp/terms"
    "$checker" adaptive-module "$tmp/terms" "$here/../AdaptiveBatchRows.lean.in" "$row" > "$tmp/AdaptiveBatchRows.lean"
    test "$(shasum -a 256 "$tmp/AdaptiveBatchRows.lean" | cut -d' ' -f1)" = 67537fc74c7733be44c7caffdd291d6b3635f4944ba308af37caf4bc659100a4
    jq -cS '.adaptive.PAY = "False"' "$tmp/terms" > "$tmp/change"
    refuse adaptive-module "$tmp/change" "$here/../AdaptiveBatchRows.lean.in" "$row"
    echo "Matched four compiled helper families and the adaptive Lean module."
fi

# Optional kernel replay for maintainers with Lean 4.30.0 and jq.
if [ "${CHECK_LEAN:-0}" = 1 ]; then
    cd "$tmp"
    jq -j '.[0]' projection.json > DeltaRow.lean
    test "$(shasum -a 256 DeltaRow.lean | cut -d' ' -f1)" = 89bb34ea9f8e8932a380fd80e2867d29e6ec1fa05459837b4adcf4d9c584dc59
    jq -j '.[0]' columns.json > DeltaColumns.lean
    test "$(shasum -a 256 DeltaColumns.lean | cut -d' ' -f1)" = 06e44fc3044649d3a2aafda23aa33199dad784a85633aa8b6f5aa4b858a2b127
    jq -j '.[0]' publish.json > DeltaPublish.lean
    test "$(shasum -a 256 DeltaPublish.lean | cut -d' ' -f1)" = fa6aeb55e4817c8565bf12138ee16a58b7a598d755f5416fe95bf29d7a3fa815
    export LEAN_PATH=$PWD
    for module in Batch Spec Totals Headroom DeltaLedger DeltaPublish DeltaExecution \
        DeltaRow DeltaBatch DeltaColumns DeltaInput DeltaChecked DeltaTotal DeltaStream \
        DeferredSpec DeferredLoop AdaptiveInduction AdaptiveSelector AdaptiveBatch AdaptiveBatchRows; do
        case "$module" in
            DeltaPublish|DeltaChecked|DeltaRow|DeltaColumns|AdaptiveBatchRows) ;;
            *) cp "$here/../$module.lean" . ;;
        esac
        lean -j1 -s65536 -o "$module.olean" "$module.lean"
        leanchecker "$module"
    done
fi
