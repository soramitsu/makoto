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
# Reference Core files lack the pinned archive identities. The projection
# must reject them even though the typed pattern checks above succeeded.
for family in count delta; do
    directory=$tmp/bundle/$family-run/package/target/release
    mkdir -p "$directory"
    cp "$fixture" "$directory/niue_fee_reconciliation"
done
refuse delta-project "$here/.." "$tmp/bundle"
refuse delta-archives "$here/.." "$tmp/bundle"

# Stage the trusted entries in dependency order, once per output path.
"$checker" induction-sources "$here/.." > "$tmp/induction"
mkdir "$tmp/stage"
"$checker" delta-stage "$tmp/induction" "$tmp/stage" > "$tmp/order"
printf '%s\n' DeferredSpec DeferredLoop AdaptiveInduction > "$tmp/expected"
cmp "$tmp/expected" "$tmp/order"
while IFS= read -r module; do
    cmp "$here/../$module.lean" "$tmp/stage/$module.lean"
done < "$tmp/order"
refuse delta-stage "$tmp/induction" "$tmp/stage"
printf '%s' '{"../Escape":"x"}' > "$tmp/invalid"
refuse delta-stage "$tmp/invalid" "$tmp/stage"
test ! -e "$tmp/Escape.lean"

# Preserve Headroom's exact five axiom sets on top of the proof series
# reader's check of every theorem, emitted file and retained observation.
printf '%s\n' '[{"X":"x"},{"sites":{}}]' > "$tmp/projected"
printf '%s\n' 'Lean (version 4.30.0, fixture)' > "$tmp/version"
cat > "$tmp/Headroom.log" <<'LOG'
'NiuePay.Batch.hasRoom_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'NiuePay.Batch.roomStepEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'NiuePay.Batch.roomRemaining' depends on axioms: [propext, Quot.sound]
'NiuePay.Batch.roomFast' depends on axioms: [propext, Classical.choice, Quot.sound]
'NiuePay.Batch.headroomBatch' depends on axioms: [propext, Classical.choice, Quot.sound]
LOG
"$checker" delta-sources "$tmp/projected" > "$tmp/source"
test "$(cat "$tmp/source")" = '{"X":"x"}'
"$checker" delta-metadata "$tmp/projected" "$tmp/version" "$tmp/Headroom.log" > "$tmp/meta"
test "$(cat "$tmp/meta")" = '{"lean":"Lean (version 4.30.0, fixture)","projection":{"sites":{}}}'
for edit in '3s/propext,/propext, Classical.choice,/' '3d' '5s/headroomBatch/roomFast/'; do
    sed "$edit" "$tmp/Headroom.log" > "$tmp/changed"
    refuse delta-metadata "$tmp/projected" "$tmp/version" "$tmp/changed"
done

# Independently reconstruct the three adaptive caller fixtures when jq
# is available. Each output covers the body digest and 75 rejected edits.
if command -v jq >/dev/null; then
    # The carry release uses the same executable helper as the deferred
    # batch. Its proof annotations leave a three-site gap before the high add.
    gzip -dc "$here/fixtures/carry-count.json.gz" > "$tmp/readers"
    jq -cS '.fns[13] | walk(if type == "object" and has("site") and .site >= 12
        then .site += 3 else . end)' "$fixture" > "$tmp/add"
    jq -cS '.fns[16]' "$fixture" > "$tmp/room"
    jq -cS '.before' "$tmp/readers" > "$tmp/before"
    jq -cS '.carry' "$tmp/readers" > "$tmp/terms"
    test "$("$checker" carry-check "$tmp/add" "$tmp/before" "$fixture")" = 16
    "$checker" carry-term "$tmp/add" > "$tmp/helper"
    jq -j '.[1].ADD' "$tmp/terms" > "$tmp/expected"
    cmp "$tmp/helper" "$tmp/expected"
    "$checker" room-term "$tmp/room" > "$tmp/helper"
    jq -j '.count[1].ROOM_ADD' "$tmp/readers" > "$tmp/expected"
    cmp "$tmp/helper" "$tmp/expected"
    carry=$here/../CarryCore.lean.in
    "$checker" carry-module "$tmp/add" "$tmp/terms" "$carry" > "$tmp/plain"
    test "$(shasum -a 256 "$tmp/plain" | cut -d' ' -f1)" = 38b71ac14f1d8e723bdcfacd64e018ee20bf668fb481af9b87dd7699e2533323
    "$checker" carry-controls "$tmp/add" "$tmp/terms" "$carry" > "$tmp/carry.json"
    test "$(shasum -a 256 "$tmp/carry.json" | cut -d' ' -f1)" = c71f6bb055d7e2f0ac2c56393d190b86ccf4b9b79a4890e9efece58c0622153a
    for edit in '.test = true' '.locals[1].origin = "Temporary"' '.locals[4].ty.Int = "U8"' \
        '.body[2].kind.Let.rv.Binary.op = "Add"' '.body[0].site = 5'; do
        jq -cS "$edit" "$tmp/add" > "$tmp/change"
        refuse carry-check "$tmp/change" "$tmp/before" "$fixture"
    done
    jq -cS '.[0].ROW = "False"' "$tmp/terms" > "$tmp/change"
    refuse carry-controls "$tmp/add" "$tmp/change" "$carry"
    refuse carry-module "$tmp/add" "$tmp/terms" "$row"
    refuse carry-term "$tmp/room"

    # Compare all changed kinds and site IDs with the original edits. The
    # independent interpreter supplied the observed errors and changed terms.
    jq -cS '{fns: []} as $empty | .batch as $batch | .record as $record |
        $empty | .fns[7] = $batch | .fns[17] = $record' "$tmp/readers" > "$tmp/count"
    jq -cS '.count[2]' "$tmp/readers" > "$tmp/bounds"
    "$checker" count-edits "$tmp/count" "$tmp/bounds" > "$tmp/plan"
    test "$(shasum -a 256 "$tmp/plan" | cut -d' ' -f1)" = 7e306650fbcf5c9b3fb1d5aaba20f7c7c150959b3ab393bebf2a3d66bfad85d9
    count=$here/../CountCore.lean.in
    jq -cS '.count | .[3] = []' "$tmp/readers" > "$tmp/terms"
    "$checker" count-module "$tmp/terms" "$count" > "$tmp/plain"
    test "$(shasum -a 256 "$tmp/plain" | cut -d' ' -f1)" = 2aa6c6854e0ae55664d7d72c52df2238fcb59d901166cb3665424520007a79e5
    refuse count-controls "$tmp/terms" "$count"
    jq -cS '.count' "$tmp/readers" > "$tmp/terms"
    "$checker" count-controls "$tmp/terms" "$count" > "$tmp/count.json"
    test "$(shasum -a 256 "$tmp/count.json" | cut -d' ' -f1)" = 2ec6b4387b93e691459b3727944d6fff94d18f376b0e673f64d105b578be5249
    for edit in '.[0].SLOW = "False"' '.[1].FAST += "roomCoreRecord "' '.[2][0] = .[2][1]' \
        '.[3][0][3] = "other fault"' '.[3][1][2] = false' '.[3][16][1] = "other rejection"' \
        '.[3][16][3] = .[1].ROOM_RECORD' '.[3][30][3] = .[1].FAST'; do
        jq -cS "$edit" "$tmp/terms" > "$tmp/change"
        refuse count-controls "$tmp/change" "$count"
    done
    jq -cS '.[0] += 1' "$tmp/bounds" > "$tmp/change"
    refuse count-edits "$tmp/count" "$tmp/change"
    refuse count-controls "$tmp/terms" "$carry"
    echo "Matched the carry and count-first modules with and without all 35 controls."

    # Compare immediate matching with eager checked calls. Both modules
    # consume expressions observed independently in the old interpreters.
    gzip -dc "$here/fixtures/records.json.gz" > "$tmp/records"
    pay=$here/payment.json
    test "$("$checker" payment-check "$pay" "$pay")" = 132
    "$checker" payment-term "$pay" > "$tmp/observed"
    jq -j '.payment[1].ROW' "$tmp/records" > "$tmp/expected"
    cmp "$tmp/observed" "$tmp/expected"
    jq -cS '.row' "$tmp/records" > "$tmp/one"
    test "$("$checker" grouped-check "$tmp/one" "$fixture")" = 131
    "$checker" grouped-term "$tmp/one" > "$tmp/observed"
    jq -j '.grouped[1].ROW' "$tmp/records" > "$tmp/expected"
    cmp "$tmp/observed" "$tmp/expected"
    jq -cS '.room' "$tmp/records" > "$tmp/fast"
    "$checker" grouped-room "$tmp/fast" > "$tmp/observed"
    jq -j '.grouped[1].ROOM_RECORD' "$tmp/records" > "$tmp/expected"
    cmp "$tmp/observed" "$tmp/expected"
    refuse grouped-check "$pay" "$fixture"
    refuse payment-check "$tmp/one" "$pay"
    refuse payment-term "$tmp/one"
    refuse grouped-term "$pay"
    jq -cS '.locals[2].origin.Source.name = "other"' "$pay" > "$tmp/change"
    refuse payment-check "$tmp/change" "$pay"
    jq -cS '.body[0].kind.Let.rv.Binary.op = "Div"' "$tmp/one" > "$tmp/change"
    refuse grouped-check "$tmp/change" "$fixture"

    payment=$here/../PayCore.lean.in
    jq -cS --slurpfile row "$pay" --slurpfile add "$tmp/add" \
        '{fns: []} | .fns[6] = $row[0] | .fns[13] = $add[0]' "$tmp/records" > "$tmp/program"
    jq -cS '.payment' "$tmp/records" > "$tmp/terms"
    "$checker" payment-module "$tmp/program" "$tmp/terms" "$payment" > "$tmp/plain"
    test "$(shasum -a 256 "$tmp/plain" | cut -d' ' -f1)" = 8c3195bfa4e38e3ba92aa5877c797b4ab12faa95ae72197615b6119831061cb2
    "$checker" payment-controls "$tmp/program" "$tmp/terms" "$payment" > "$tmp/pay.json"
    test "$(shasum -a 256 "$tmp/pay.json" | cut -d' ' -f1)" = 69834dcd70d78f056a0f6888bf701219d6c1cd5621fefc26da6ba8a9637049ba
    jq -cS '.[0].ITERATION = "False"' "$tmp/terms" > "$tmp/change"
    refuse payment-controls "$tmp/program" "$tmp/change" "$payment"
    refuse payment-module "$tmp/program" "$tmp/terms" "$grouped"

    jq -cS '.row as $row | .room as $room | {fns: []} | .fns[6] = $row | .fns[17] = $room' \
        "$tmp/records" > "$tmp/program"
    jq -cS '.grouped' "$tmp/records" > "$tmp/terms"
    "$checker" grouped-module "$tmp/program" "$tmp/terms" "$grouped" > "$tmp/plain"
    test "$(shasum -a 256 "$tmp/plain" | cut -d' ' -f1)" = df2fb822de9f76e6fda2268db31d45df82efd673fa6c061bf8525ed5dab0ae67
    "$checker" grouped-controls "$tmp/program" "$tmp/terms" "$grouped" > "$tmp/grouped.json"
    test "$(shasum -a 256 "$tmp/grouped.json" | cut -d' ' -f1)" = 4b9d0321a2935996ea141ce7586ea7245258de660e18e63d44e258a4fcaf806e
    for edit in '.[0].FAST = "False"' '.[1].ROW = "False"' '.[1].ROOM_RECORD = "False"'; do
        jq -cS "$edit" "$tmp/terms" > "$tmp/change"
        refuse grouped-controls "$tmp/program" "$tmp/change" "$grouped"
    done
    refuse grouped-module "$tmp/program" "$tmp/terms" "$payment"
    echo "Matched the payment and grouped rows and all 21 distinguishing examples."

    # Interpret the complete scalar release chain using the original
    # mutation plan. The offsets refer to the compact, sorted Core bytes.
    gzip -dc "$here/fixtures/scalar.json.gz" > "$tmp/scalar"
    jq -cSj '.base' "$tmp/scalar" > "$tmp/base"
    jq -cSj '.plan' "$tmp/scalar" > "$tmp/plan"
    jq -j '.examples' "$tmp/scalar" > "$tmp/examples"
    jq -j '.linked' "$tmp/scalar" > "$tmp/Linked.lean"
    "$checker" scalar baseline "$tmp/base" > "$tmp/out"
    test "$(shasum -a 256 "$tmp/out" | cut -d' ' -f1)" = f38f5d4f9d39a6c3f4c4672eb290c88a55853ae883a397929d316b5de7f9914b
    jq -cSj '.[0]' "$tmp/out" > "$tmp/terms"
    "$checker" baseline-controls "$tmp/base" "$tmp/terms" "$tmp/plan" > "$tmp/observed"
    test "$(shasum -a 256 "$tmp/observed" | cut -d' ' -f1)" = e6ba9d2be47d7e4beebe7736d2fa40828f6fdcb6d14ec35e8d052702b3b62c07
    core=$here/../CoreRow.lean.in
    : > "$tmp/empty"
    "$checker" baseline-module "$tmp/terms" "$core" "$tmp/empty" > "$tmp/plain"
    test "$(shasum -a 256 "$tmp/plain" | cut -d' ' -f1)" = 7e8d3c9657d1fe842f24a83af07435fb4adc541410d5f8687caf2b4863ef64b5
    "$checker" baseline-module "$tmp/terms" "$core" "$tmp/examples" > "$tmp/CoreRow.lean"
    test "$(shasum -a 256 "$tmp/CoreRow.lean" | cut -d' ' -f1)" = e50a6adb352025956c5c12d3f6f17813866f138832ab0d4aaaa38c47cbd67ef7
    jq -cS '.[0][1] = "unknown binary op"' "$tmp/plan" > "$tmp/change"
    refuse baseline-controls "$tmp/base" "$tmp/terms" "$tmp/change"
    sed 's/@ROW@/@ROW@@ROW@/' "$core" > "$tmp/change"
    refuse baseline-module "$tmp/terms" "$tmp/change" "$tmp/examples"
    jq -cS '.fns[7].body[0].kind.Let.rv.Len.local = 0' "$tmp/base" > "$tmp/change"
    refuse scalar baseline "$tmp/change"

    headroom=$here/headroom.json
    jq -cS --slurpfile add "$tmp/add" '.fns[13] = $add[0]' "$tmp/base" > "$tmp/wide"
    jq -cS --slurpfile pay "$pay" '.fns[6] = $pay[0]' "$tmp/wide" > "$tmp/immediate"
    jq -cS --slurpfile h "$headroom" '.fns[14] = {"name":{"module":"reconciliation","name":"stub14"}}
        | .fns[15] = $h[0].has | .fns[16] = $h[0].add
        | .fns[17] = $h[0].regular | .fns[7] = $h[0].batch' "$tmp/immediate" > "$tmp/head"
    jq -cS --slurpfile h "$headroom" --slurpfile one "$tmp/one" \
        '.fns[6] = $one[0] | .fns[17] = $h[0].grouped' "$tmp/head" > "$tmp/eager"
    jq -cS --slurpfile h "$headroom" '.fns[7] = $h[0].count_batch | .fns[17] = $h[0].count' \
        "$tmp/eager" > "$tmp/first"
    for profile in carry payment room grouped count; do
        case "$profile" in
            carry) input=wide; previous=base; template=$carry; expected=carry ;;
            payment) input=immediate; previous=base; template=$payment; expected=pay ;;
            room) input="head"; previous=immediate; template=$here/../RoomCore.lean.in; sites=452 ;;
            grouped) input=eager; previous="head"; template=$grouped; expected=grouped; sites=450 ;;
            count) input=first; previous=eager; template=$count; expected=count; sites=450 ;;
        esac
        case "$profile" in
            room|grouped|count)
                test "$("$checker" typed-headroom "$profile" "$tmp/$input" "$fixture" "$headroom" "$pay")" = "$sites"
                ;;
        esac
        "$checker" related-controls "$profile" "$tmp/$input" "$tmp/$previous" "$template" > "$tmp/out"
        if [ "$profile" = room ]; then
            jq -j '.[0][0]' "$tmp/out" > "$tmp/RoomCore.lean"
            test "$(shasum -a 256 "$tmp/RoomCore.lean" | cut -d' ' -f1)" = df70bc57647c73af56a3448ead026127b451ecf924627438a4450d95cffe113a
            "$checker" related room "$tmp/head" "$tmp/immediate" "$template" > "$tmp/out"
            jq -j '.[0][0]' "$tmp/out" > "$tmp/plain"
            test "$(shasum -a 256 "$tmp/plain" | cut -d' ' -f1)" = 59ec39f5a962b6042599ce686dc2cd46ebed146d8a19bed195710c7e0f32232d
        else
            jq -cj '.[0]' "$tmp/out" > "$tmp/observed"
            cmp "$tmp/observed" "$tmp/$expected.json"
        fi
    done
    for edit in '.fns[15].test = true' '.fns[16].body[1].site = .fns[16].body[0].site' \
        '.fns[17].locals[1].ghost = true' '.fns[7].params[0].mode = "Ref"' \
        '.fns[15].body[0].kind.Let.rv.Cast.wrapping = true'; do
        jq -cS "$edit" "$tmp/head" > "$tmp/change"
        refuse typed-headroom room "$tmp/change" "$fixture" "$headroom" "$pay"
    done
    refuse related-controls room "$tmp/head" "$tmp/base" "$here/../RoomCore.lean.in"
    "$checker" count-observe "$tmp/first" "$tmp/bounds" > "$tmp/observed"
    jq -cSj '.count[3]' "$tmp/readers" > "$tmp/expected"
    cmp "$tmp/observed" "$tmp/expected"
    echo "Matched the six scalar translations and all 76 structural and semantic controls."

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
                regular="payment-first"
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

# Archive observations are data. Test the native joins separately from
# the production pin, which must reject this compact modeled bundle.
retained=$tmp/retained
work=$tmp/observers
mkdir -p "$retained/proof" "$retained/checks" "$work"
echo '{"files":80,"fingerprint":"modeled"}' >"$work/identity"
refuse retained-start "$work"
echo '{"a":7}' >"$work/source"
echo 54 >"$work/mutations"
cat >"$work/proof-report" <<'JSON'
{"lean":"example","modules":{"A":{"theorems":[1,2]}},
 "projection":{"controls":[1],"sites":{"a":5,"b":10},
               "row":{"controls":[]},"columns":{"controls":[1,2]}}}
JSON
cp "$work/proof-report" "$retained/proof/report.json"
for suffix in log lean olean; do : >"$retained/proof/A.$suffix"; done
test "$("$checker" retained-version "$retained")" = example
echo '{"rows":21000000,"snapshots":240}' >"$work/seeds"
echo '{"snapshots":10,"rejected":["a","b"]}' >"$work/threshold"
for key in seeds threshold; do cp "$work/$key" "$retained/checks/$key.json"; done
echo '{"cpu":"model","samples":120,"missed":[]}' >"$work/quiet"
echo 'quiet' >"$work/quiet.md"
cp "$work/quiet" "$retained/quiet.json"
cp "$work/quiet.md" "$retained/quiet.md"
echo 'ordered prefixes' >"$work/prefixes"
echo '{' >"$work/timings"
for key in study hold-delta hold-difference; do
    mkdir "$retained/$key"
    field='"samples":120'
    if [ "$key" != study ]; then
        echo ',' >>"$work/timings"
        field='"pairs":1800'
        cp "$work/prefixes" "$retained/$key/prefixes.csv"
    fi
    echo "{\"cpu\":\"model\",$field,\"missed\":[1]}" >"$retained/$key.json"
    echo "$key" >"$retained/$key.md"
    printf '"%s":[%s,"%s\\n"]' "$key" "$(cat "$retained/$key.json")" "$key" >>"$work/timings"
done
echo '}' >>"$work/timings"
mkdir "$retained/count-run" "$retained/delta-run" "$retained/quiet"
n=1
while [ "$n" -le 16 ]; do
    dir=$retained/quiet/$n
    mkdir "$dir"
    awk -v id="$n" 'BEGIN {print "stream"; for (i=0;i<600;i++) print id}' >"$dir/trials.csv"
    n=$((n+1))
done
"$checker" retained-summary "$retained" "$work" >"$tmp/summary"
grep -q '"pairs": 9600' "$tmp/summary"
grep -q '"sites": 15' "$tmp/summary"
grep -q '"independent": false' "$tmp/summary"
refuse retained-independent "$retained" "$work"
echo '{"rows":21000000,"snapshots":240,"independent":true}' >"$work/seeds"
"$checker" retained-independent "$retained" "$work" >"$tmp/summary"
grep -q '"independent": true' "$tmp/summary"
: >"$retained/proof/unlisted"
refuse retained-independent "$retained" "$work"
rm "$retained/proof/unlisted"
echo 'changed' >>"$retained/hold-difference/prefixes.csv"
refuse retained-independent "$retained" "$work"
cp "$work/prefixes" "$retained/hold-difference/prefixes.csv"
echo 'changed' >>"$retained/study.md"
refuse retained-independent "$retained" "$work"
echo study >"$retained/study.md"
echo 'extra' >>"$retained/quiet/2/trials.csv"
refuse retained-independent "$retained" "$work"
cp "$retained/quiet/1/trials.csv" "$retained/quiet/2/trials.csv"
refuse retained-independent "$retained" "$work"
echo 'Matched both retained study modes and rejected seven changed inputs.'


# Optional kernel replay for maintainers with Lean 4.30.0 and jq.
if [ "${CHECK_LEAN:-0}" = 1 ]; then
    cd "$tmp"
    jq -j '.[0]' projection.json > DeltaRow.lean
    test "$(shasum -a 256 DeltaRow.lean | cut -d' ' -f1)" = 89bb34ea9f8e8932a380fd80e2867d29e6ec1fa05459837b4adcf4d9c584dc59
    jq -j '.[0]' columns.json > DeltaColumns.lean
    test "$(shasum -a 256 DeltaColumns.lean | cut -d' ' -f1)" = 06e44fc3044649d3a2aafda23aa33199dad784a85633aa8b6f5aa4b858a2b127
    jq -j '.[0]' publish.json > DeltaPublish.lean
    test "$(shasum -a 256 DeltaPublish.lean | cut -d' ' -f1)" = fa6aeb55e4817c8565bf12138ee16a58b7a598d755f5416fe95bf29d7a3fa815
    export LEAN_PATH="$PWD"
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
    jq -j '.[0]' carry.json > CarryCore.lean
    jq -j '.[0]' count.json > CountCore.lean
    jq -j '.[0]' pay.json > PayCore.lean
    jq -j '.[0]' grouped.json > GroupedCore.lean
    for module in Instructions Linked CoreRow CarryCore PayCore RoomCore GroupedCore CountCore; do
        if [ "$module" = Instructions ]; then cp "$here/../Instructions.lean" .; fi
        lean -j1 -s131072 -o "$module.olean" "$module.lean"
        leanchecker "$module"
    done
fi
