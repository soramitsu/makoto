#!/bin/sh
# Loan the real STREAMED_METADATA and STREAMED_HEADER constants to a
# small Core helper. The legacy Norito functions inline these values.
set -eu
tool=$1
norito=$2
dir=$(mktemp -d "$3/literals.XXXXXXXX")
jq -c '
    [15,14,15] as $refs |
    .consts as $c |
    {test:false,effects:[],intrinsic:null,params:[],locals:[],ret:"Unit",
     body:[{kind:{Return:{value:null}}}]} as $fn |
    {types,consts,fns:[
      ($fn | .body |= [{kind:{Call:{
        callee:{Fn:1},args:($refs|map({Const:.})),dst:null,ghost_args:[]}}}] + .),
      ($fn | .params=[$refs|keys[]|{local:.,mode:"Ref"}] |
             .locals=[$refs[]|{ty:$c[.].ty,ghost:false}])
    ]}' "$norito" > "$dir/core"
"$tool" model "$dir/core" 0 > "$dir/model"
# On a pure closure, only the format changes. This also checks that the
# vector projection renumbers constant loans and nested types identically.
jq -cSj '.format = "makoto.vector-model.v1"' "$dir/model" > "$dir/vector.expected"
"$tool" vector-model "$dir/core" 0 > "$dir/vector"
cmp "$dir/vector.expected" "$dir/vector"
{
    printf 'makoto.core.v1\000'
    cat "$dir/vector.expected"
} > "$dir/domain"
if command -v sha256sum >/dev/null 2>&1; then pin=$(sha256sum < "$dir/domain")
else pin=$(shasum -a 256 < "$dir/domain")
fi
"$tool" vector-digest "$dir/core" 0 > "$dir/pin"
printf 'sha256:%s\n' "${pin%% *}" | cmp - "$dir/pin"
jq -e '
    [.fns[0].body[0].kind.Call.args[].Const] == [0,1,0] and
    (.consts|length)==2 and (.types|length)==2 and
    .types[0].Struct.fields[0].ty == {Enum:1} and
    .types[1].Enum.variants == ["Fixed","Compact","Dense"] and
    .consts[0].ty == {Struct:0} and .consts[0].value.kind.Struct[0] == 0 and
    .consts[0].value.kind.Struct[1][0].kind == {Variant:[1,2]} and
    (.consts[1].value.kind.Array|length)==40 and
    .consts[1].value.kind.Array[0].kind.Int == "78" and
    ([.consts[] | .. | objects | select(has("kind"))] |
       length==45 and all(.span=={file:4294967295,hi:0,lo:0}))' "$dir/model" >/dev/null

# Renumber the two loans, move a span, edit a dead constant and expand
# the fieldless variant. Each change must preserve the canonical bytes.
jq '.consts[15].value.kind.Struct[1][0].kind.Variant += [[]] |
    .consts[14].value.kind.Array[0].span.file = 42 |
    .consts[0].value.kind.Array[0].kind.Int = "3" |
    .consts |= [.[14],.[0],.[15]] |
    .fns[0].body[0].kind.Call.args = [{Const:2},{Const:0},{Const:2}]' \
    "$dir/core" > "$dir/moved"
"$tool" model "$dir/moved" 0 > "$dir/again"
cmp "$dir/model" "$dir/again"
jq '.consts[14].value.kind.Array[0].kind.Int = "79"' "$dir/core" > "$dir/changed"
"$tool" model "$dir/changed" 0 > "$dir/other"
jq -e '.consts[1].value.kind.Array[0].kind.Int == "79"' "$dir/other" >/dev/null
if cmp -s "$dir/model" "$dir/other"; then exit 1; fi

# A payload-bearing arm must keep its typed value, including nested Some.
jq '.types[9].Enum.payloads = [[],[],[{Option:"Bool"}]] |
    .consts[15].value.kind.Struct[1][0].kind.Variant +=
      [[{ty:{Option:"Bool"},kind:{Some:{ty:"Bool",kind:{Bool:false}}}}]]' \
    "$dir/core" > "$dir/payload"
"$tool" model "$dir/payload" 0 > "$dir/arm"
jq -e '.consts[0].value.kind.Struct[1][0].kind.Variant[2][0].kind.Some.kind ==
    {Bool:false}' "$dir/arm" >/dev/null

refuse() {
    for mode in model vector-digest; do
        rc=0
        "$tool" "$mode" "$dir/bad" 0 > "$dir/out" 2> "$dir/err" || rc=$?
        if [ "$rc" -ne 1 ] || [ -s "$dir/out" ] || [ ! -s "$dir/err" ]; then
            echo "$mode failed to reject $1 cleanly" >&2
            exit 1
        fi
    done
}

# An allocating intrinsic must retain both fields. Project a standalone
# definition to avoid introducing a call with the wrong signature.
cat > "$dir/reserve" <<'EOF'
{"fns":[{"test":false,"ret":"Bool","body":null,"intrinsic":{"Heap":"VecTryReserve"},
"effects":["Alloc"],"params":[{"local":0,"mode":"RefMut"},{"local":1,"mode":"Value"}],
"locals":[{"ghost":false,"ty":{"Vec":{"Int":"U8"}}},{"ghost":false,"ty":{"Int":"Usize"}}]}],
"consts":[],"types":[]}
EOF
jq -cSj '.format = "makoto.vector-model.v1" | .fns[0] |=
    (del(.test) | .body = [] | .locals |= map(.ty))' "$dir/reserve" > "$dir/heap.expected"
"$tool" vector-model "$dir/reserve" 0 > "$dir/heap"
cmp "$dir/heap.expected" "$dir/heap"
for edit in '.fns[0].effects += ["Io"]' '.fns[0].intrinsic.Heap = "VecEnvCopy"' \
    '.fns[0].body = []' '.fns[0].test = true'
do
    jq "$edit" "$dir/reserve" > "$dir/bad"
    refuse "$edit"
done

for edit in \
    '.fns[0].body[0].kind.Call.args[1].Const = 99' \
    '.consts[15].value.kind.Struct[0] = 2' \
    '.consts[15].value.kind.Struct[1][0].kind.Variant[1] = 3' \
    '.consts[15].value.kind.Struct[1][0].kind.Variant += [[{ty:"Unit",kind:"Unit"}]]' \
    '.consts[14].value.kind.Array[0].kind = {Local:0}' \
    '.consts[14].value.kind.Array[0].kind.Int = "256"' \
    'del(.consts[14].value.kind.Array[0])'
do
    jq "$edit" "$dir/core" > "$dir/bad"
    refuse "$edit"
done

# Inline operands also retain the distinction between decimal strings,
# width-limited words, unbounded integers and arrays of bytes.
for payload in \
    '[{"Int":"U128"},{"Int":{"ty":"U128","value":"340282366920938463463374607431768211455"}}]' \
    '[{"Int":"I8"},{"Int":{"ty":"I8","value":"-128"}}]' \
    '["BigUint",{"BigInt":{"unsigned":true,"value":"340282366920938463463374607431768211456"}}]' \
    '[{"Array":[{"Int":"U8"},2]},{"Bytes":[0,255]}]'
do
    jq --argjson p "$payload" '.fns = [.fns[0]] | .fns[0].ret = $p[0] |
        .fns[0].body = [{kind:{Return:{value:{Const:$p[1]}}}}]' "$dir/core" > "$dir/inline"
    "$tool" model "$dir/inline" 0 > "$dir/model"
    jq -e --argjson p "$payload" '.fns[0].body[0].kind.Return.value.Const == $p[1]' "$dir/model" >/dev/null
done
for invalid in \
    '{"Int":{"ty":"U128","value":"340282366920938463463374607431768211456"}}' \
    '{"Int":{"ty":"I8","value":"-129"}}' '{"Int":{"ty":"I8","value":"128"}}' \
    '{"Int":{"ty":"U32","value":"-1"}}' '{"Int":{"ty":"U32","value":"00"}}' \
    '{"BigInt":{"unsigned":true,"value":"-1"}}' '{"BigInt":{"unsigned":false,"value":"-0"}}' \
    '{"BigInt":{"value":"0"}}' '{"Bytes":[-1]}' '{"Bytes":[256]}' '{"Bytes":["1"]}'
do
    jq --argjson value "$invalid" '.fns[0].body[0].kind.Return.value.Const = $value' "$dir/inline" > "$dir/bad"
    refuse "$invalid"
done
