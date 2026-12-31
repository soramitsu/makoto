#!/bin/sh
# Core 0.2 wire examples. Expected bytes come from literals and the
# independent S1 inventories, never from the reader being checked.
set -eu
tool=$1
tmp=$2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
inventory=$here/../../formal/lean/audit/S1/inventory

reject() {
    printf '%s\n' "$3" > "$tmp/input02"
    rc=0
    "$tool" "$1" "$2" "$tmp/input02" > "$tmp/out02" 2> "$tmp/err02" || rc=$?
    if [ "$rc" -ne 1 ] || [ -s "$tmp/out02" ] || [ ! -s "$tmp/err02" ]; then
        echo "expected refusal of $1 $2 $3" >&2
        exit 1
    fi
}

encode() {
    printf '%s\n' "$2" > "$tmp/input02"
    "$tool" encode-02 "$1" "$tmp/input02" > "$tmp/out02"
    diff -u "$tmp/canonical02" "$tmp/out02"
    if [ -n "$3" ]; then
        added=$("$tool" added-02 "$1" "$tmp/input02")
        if [ "$added" != "$3" ]; then
            echo "added-02 $1 $2 returned $added, expected $3" >&2
            exit 1
        fi
    fi
}

# Optional third argument checks whether the node itself is new in 0.2.
# Optional fourth argument is a second spelling of the same value.
sample() {
    printf '%s\n' "$2" > "$tmp/canonical02"
    encode "$1" "$2" "${3:-}"
    if [ "$#" -eq 4 ]; then
        encode "$1" "$4" "$3"
        reject check-02 "$1" "$4"
    fi
}

sample IntTy '"U128"'
sample IntTy '"I128"'
for ty in Box Vec Shared Mutex; do sample Ty "{\"$ty\":{\"Int\":\"U8\"}}"; done
sample Ty '{"Atomic":{"Int":"U64"}}'
sample Ty '{"Task":"Unit"}'
sample Ty '{"MathMap":["MathInt","Bool"]}'
sample Ty '{"MathSet":"MathNat"}'
sample Ty '{"Int":"I128"}'
reject encode-02 Ty '{"MathMap":["Bool"]}'

span='{"file":4294967295,"hi":0,"lo":0}'
record='{"copy":true,"fields":[{"name":"a","ty":{"Int":"U8"}}],"name":{"module":"main","name":"P"},"span":'$span'}'
sample StructDef "$record" '' "$(printf '%s' "$record" | jq -c '. + {linear:false,origin:null}')"
for origin in Tuple Closure FnType Instance; do
    sample StructDef "$(printf '%s' "$record" | jq -cS --arg kind "$origin" '. + {linear:true,origin:$kind}')"
done
enum='{"name":{"module":"main","name":"E"},"span":'$span',"variants":["A","B"]}'
sample EnumDef "$enum" '' "$(printf '%s' "$enum" | jq -c '. + {payloads:[],origin:null}')"
sample EnumDef "$enum" '' "$(printf '%s' "$enum" | jq -c '. + {payloads:[[],[]]}')"
sample EnumDef "$(printf '%s' "$enum" | jq -cS '. + {origin:"FnType",payloads:[[],[{Int:"U8"},"Bool"]]}')"
reject encode-02 EnumDef "$(printf '%s' "$enum" | jq -c '. + {payloads:[[],null]}')"

effects='["Io","Alloc","Fs","Net","Time","Rand","Env","Thread"]'
sample Effect '"Io"' false
for effect in Alloc Fs Net Time Rand Env Thread; do sample Effect "\"$effect\"" true; done
reject added-02 Effect '"Ffi"'
sample ClauseOrigin '"Intrinsic"'
prefix='{"body":null,"decreases":[],"effects":'$effects',"ensures":[],"intrinsic":'
suffix=',"locals":[],"name":{"module":"@builtin","name":"f"},"params":[],"public":true,"requires":[],"ret":"Unit","span":'$span',"test":false}'
func=${prefix}null$suffix
sample Func "$func" '' "$(printf '%s' "$func" | jq -cS '. + {
    partial:false,clear_registers:false,inline_always:false,contract_cases:[],trait_contract:null}')"
sample Func "$(printf '%s' "$func" | jq -cS '. + {
    clear_registers:true,contract_cases:["x"],trait_contract:{ensures:[],requires:[]}}')"
partial=$(printf '%s' "$func" | jq -cS '.partial=true')
sample Func "$partial"

# Pin both the number of operations and the first services host call.
jq -ec 'def ops($name; $n):
    .checks[] | select(.[0]==$name and .[1]=="pairs") | .[4] | map(.[0])
    | select((unique|length)==$n) | .[];
    {Heap:ops("HeapOp";19)}, {Sync:ops("SyncOp";18)}' \
    "$inventory/rules/intrinsics.json" > "$tmp/ops02"
jq -ec '.records | map(.[0]) | .[index("EnvGet"):] | select((unique|length)==21)
    | .[] | {Host:.}' "$inventory/hosts/rules.json" >> "$tmp/ops02"
test "$(wc -l < "$tmp/ops02")" -eq 58
printf '%s\n' '"PrintBytes"' '"EprintBytes"' '"PrintBigInt"' '"PrintBigUint"' >> "$tmp/ops02"
while IFS= read -r intrinsic; do
    sample Intrinsic "$intrinsic" true
    sample Func "$prefix$intrinsic$suffix"
done < "$tmp/ops02"
sample Intrinsic '"Println"' false
sample Intrinsic '"ReadByte"' false
jq -ec '.records | map(.[0]) | .[:index("EnvGet")] | select((unique|length)==31)
    | .[] | {Host:.}' "$inventory/hosts/rules.json" > "$tmp/legacy02"
test "$(wc -l < "$tmp/legacy02")" -eq 31
while IFS= read -r intrinsic; do
    sample Intrinsic "$intrinsic" false
done < "$tmp/legacy02"
reject added-02 Intrinsic '{"Heap":"TaskJoin"}'
reject encode-02 Intrinsic '{"Host":"recv"}'

while IFS= read -r kind; do
    sample StmtKind "$kind" true
    sample Stmt '{"kind":'"$kind"',"site":3,"span":'"$span"'}'
done <<'STATEMENTS'
{"Break":{"depth":1}}
{"Continue":{"depth":0}}
{"VariantCheck":{"place":{"local":2,"proj":[]},"variant":1}}
{"RangeCheck":{"hi":{"Copy":2},"hi_dst":4,"lo":{"Copy":1},"lo_dst":3,"place":{"local":0,"proj":[]}}}
{"Drop":{"place":{"local":5,"proj":[]}}}
{"Spawn":{"args":[{"Move":0}],"callee":7,"dst":1}}
{"WithLock":{"args":[{"Const":0}],"callee":2,"dst":null,"mutex":{"local":0,"proj":[]}}}
{"WithLock":{"args":[],"callee":2,"dst":4,"mutex":{"local":0,"proj":[]}}}
STATEMENTS
sample StmtKind '"Unreachable"' false
loop='{"While":{"body":[],"cond":{"Copy":0},"decreases":[],"head":[],"invariants":[]}}'
sample StmtKind "$loop" false "$(printf '%s' "$loop" | jq -c '.While.unroll=false')"
reject encode-02 StmtKind '{"Break":{"depth":-1}}'

sample Rvalue '{"Variant":{"index":0,"ty":1}}' false '{"Variant":{"fields":[],"index":0,"ty":1}}'
sample Rvalue '{"Variant":{"fields":[{"Copy":2}],"index":1,"ty":1}}' true
sample Rvalue '{"Tag":{"local":1,"proj":[]}}' true
sample Rvalue '{"Unbox":{"Move":0}}' true
sample Rvalue '{"Unpack":{"Move":0}}' true
sample Rvalue '{"Coerce":{"Copy":0}}' false
sample Pattern '{"Bind":{"binds":[3,null],"variant":1}}'
sample Place '{"local":0,"proj":["Deref",{"Variant":2},{"Field":0},{"Range":[1,2]}]}'
sample Proj '"Deref"' true
sample Proj '{"Variant":2}' true
sample Proj '{"Field":0}' false
sample Proj '{"Index":1}' false
sample Proj '{"Range":[1,2]}' true
reject added-02 Proj '{"Range":[1]}'
sample Arg '{"Const":4}'
sample ConstVal '{"Bytes":[1,2,255]}'
sample ConstVal '{"Int":{"ty":"U128","value":"340282366920938463463374607431768211455"}}'
sample ConstVal '{"Int":{"ty":"I128","value":"-5"}}'
reject encode-02 ConstVal '{"Bytes":[256]}'
reject encode-02 ConstVal '{"Int":{"ty":"I128","value":-5}}'
reject added-02 Rvalue '{"Variant":{"fields":null,"index":0,"ty":1}}'

term() { printf '{"kind":%s,"span":%s,"ty":"Bool"}' "$1" "$span"; }
int() { printf '{"kind":{"Int":"%s"},"span":%s,"ty":"MathInt"}' "$1" "$span"; }
map=$(term '"MapEmpty"')
set_term=$(term '"SetEmpty"')
while IFS= read -r kind; do
    sample SpecKind "$kind" true
    sample Spec "$(term "$kind")"
done <<TERMS
"MapEmpty"
{"MapInsert":[$map,$(int 1),$(int 2)]}
{"MapRemove":[$map,$(int 1)]}
{"MapGet":[$map,$(int 1)]}
{"MapDom":$map}
"SetEmpty"
{"SetInsert":[$set_term,$(int 1)]}
{"SetRemove":[$set_term,$(int 1)]}
{"SetContains":[$set_term,$(int 1)]}
{"SetLen":$set_term}
{"Tag":$(int 0)}
{"Capacity":$(int 0)}
{"BigBits":["BitNot",[$(int 1)]]}
{"Variant":[2,1,[$(int 5)]]}
TERMS
sample SpecKind '{"Coerce":'"$map"'}' false
sample SpecKind '{"Variant":[2,1]}' false '{"Variant":[2,1,[]]}'
sample SpecPattern '{"Bind":{"binders":[null,{"id":9,"name":"x","range":null,"ty":{"Int":"U8"}}],"variant":0}}'
reject encode-02 SpecKind '{"Variant":[2]}'
reject encode-02 SpecKind '{"Variant":[2,1,[],0]}'

# Round-trip a whole program from both canonical UTF-8 and escaped ASCII.
program=$(jq -ncS --argjson span "$span" --argjson f "$partial" --argjson e "$enum" '
    def stmt: {kind:.,site:3,span:$span};
    {package:"東京\\p",files:["src/main.mkt","src/\"一\n\u0001🌱.mkt"],entry:null,
     types:[{Enum:($e + {payloads:[[],[{Vec:{Int:"U8"}}]]})}],
     consts:[],spec_fns:[],lemmas:[],examples:[],
     fns:[($f | .body=[
        ({Let:{dst:1,rv:{Tag:{local:0,proj:[]}}}} | stmt),
        ({Switch:{scrutinee:{Move:0},arms:[{pattern:{Bind:{variant:1,binds:[2]}},
            body:[({Drop:{place:{local:2,proj:[]}}} | stmt)]}]}} | stmt)])]}')
sample Program "$program" '' "$(printf '%s' "$program" | jq -a .)"
# Independently computed over makoto.core.v1, NUL and the UTF-8 JSON without LF.
"$tool" check-02 Program "$tmp/canonical02" > "$tmp/out02"
printf '%s\n' 'sha256:008bdc7779db2ca20f9195a60f7da0d0690717462aa9471f18ec7ceee2e5ed49' | diff -u - "$tmp/out02"
