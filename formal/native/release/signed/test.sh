#!/bin/sh
# Replay the signed Norito Core used for the optimized image. Check each
# statement against its pre-port bytes before exercising malformed bindings.
set -eu
[ "$#" -ge 1 ] && [ "$#" -le 2 ] || { echo "usage: $0 library.core.json [checker]" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/signed-clauses.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
[ "$(printf 9007199254740993 | jq -acS .)" = 9007199254740993 ] || exit 1
jq -acS . "$1" > "$tmp/core"
if [ "$#" -eq 1 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/signed
else
    checker=$(CDPATH='' cd "$(dirname "$2")" && pwd)/$(basename "$2")
fi
cd "$tmp"
while read -r name expected; do
    "$checker" "$name" core > out
    [ "$(shasum -a 256 < out | cut -d ' ' -f 1)" = "$expected" ]
done <<'GOLDEN'
header-readers b5dbc31f5298e7fce04e444ae20d3bf04e76c7c671f36476473e8972689ce7db
strings 900515afb3a0d80f888bb1cee0273fddaf7a1bcdb0ca45dc2799252f7e877b02
spans 1061d6df9d31730c7811667be5874b359ae2e4653b07e45a9376a7f1e052aa67
tagged ff483e0fedf1a4a918d37299ff0d84e8cf74d1cab12b72f5fb7e0fa5a2ec04d1
lengths 2f1563720d4481922f6ce446c174f05403472382d1619f3bcf3d567af9cf6b86
start 6d1a709d2802b2ccaa37f52de1dd5fb2b62eca5fc11d4b231467cf5936dc9238
seal b51d807523238bd8628e0a37cc8e1cd93967361da54ff04cf903b3ec04f29dca
header-body 657d68668b63212286c1b2e88c37bfa44d686ed579e45492e924880bbd960a0e
word-body 178a3251211b5e91075af37e6c9bfa629a49337292dce0777d7f29ba03894a90
header 46ff52196f534a7184ee08273ddf81dfa1b318336d4282d8d9d6794039b0869a
word ee28824390272ba5a5f09a96de89cca6d0a113dbb155a74a03cc168a905e1f24
public 535b3aef186d44fdb0dbae07dbc768c71e9c83cf236fba52e271b677dab38d7c
span-write c00108619b98b14af7187606b778194c36c78f256d7f208e7cf163adce74cb3a
assign 89d42962349c2dcc82d6f652fc4d6085c2ae8c9e4c0d86838bf0abbe5a15f65f
assign-control ec330f4d7a80f6e6baf4834f2a3dc8f4ea528a595738857216d7b3b9fa3a875f
text-write 68d07562b5b2f8e6811e32b2ddf78bee00196f3f350882192a0f6fba50a1ad2e
write_bytes 59c63a42dfc0d9d60cf28b23086dcbf04f72110dfd1874053aee15b78e1bb7eb
write_field 2679b21273eaee146451b7f728140d521fd19be192009420f1bd0480f1f6bd39
GOLDEN
reject() {
    jq -acS "$2" core > bad
    mode=$1
    shift 2
    if "$checker" "$mode" bad "$@" > out 2> error || [ -s out ]; then
        echo "unexpected acceptance or partial statement for $mode" >&2
        exit 1
    fi
    grep -q 'unsupported signed Core contract' error
}
# Preserve ordered option arms, signed binder types and predicate sets.
"$checker" open-reader core 69 > out
test "$(shasum -a 256 < out | cut -d ' ' -f 1)" = a26c6ae72e48f6f1814b44a630d57ec25d17e65ea613512d17d19f36b135f1bc
if "$checker" open-reader core 70 > out 2> error || [ -s out ]; then exit 1; fi
grep -q 'unsupported signed Core contract' error
reject header-readers '.fns[70].ensures=[]'
reject header-readers '.fns[70].ensures[0].origin="Inline"'
reject header-readers '.fns[71].ensures[0].prop.kind.Match[0].kind={"Int":"0"}'
reject header-readers '.fns[71].ensures[0].prop.kind.Match[1][1].pattern="Some"'
reject header-readers '.fns[71].ensures[0].prop.kind.Match[1][0].body.kind={"Local":3}'
reject header-readers '.fns[71].ensures[0].prop.kind.Match[1][0].body.kind.Binary[0]="Or"'
reject header-readers '.fns[71].ensures[0].prop.kind.Match[1][0].body.kind={"Int":"-1"}'
reject header-readers '.types[8].Struct.name.module="changed"'
reject header-readers '(.spec_fns[]|select(.name.module=="frame" and .name.name=="bounded_metadata").name.module)="other"'
reject open-reader '.types[7].Struct.name.name="Header"' 69
reject open-reader '.fns[69].ensures[0].prop.kind.Match[1][0].body.kind={"Local":4}' 69
reject open-reader '(.spec_fns[]|select(.name.module=="frame" and .name.name=="valid").name.name)="word"' 69
# Pin text::assign to its linked function ID and four signed clauses.
"$checker" assign core 153 > out
test "$(shasum -a 256 < out | cut -d ' ' -f 1)" = 89d42962349c2dcc82d6f652fc4d6085c2ae8c9e4c0d86838bf0abbe5a15f65f
if "$checker" assign core 152 > out 2> error || [ -s out ]; then exit 1; fi
grep -q 'unsupported signed Core contract' error
reject assign '.fns[153].public=false'
reject assign '.fns[153].ret="U32"'
reject assign '.fns[153].params[0].mode="Ref"'
reject assign 'del(.fns[153].ensures[0])'
reject assign '.fns[153].ensures[2].origin="Inline"'
reject assign '.spec_fns[39].name.module="other"'
reject assign '(.types[]|select(.Struct.name.name=="Text").Struct.name.module)="other"'
reject assign '.fns[153].ensures[0].prop.kind.Binary[0]="Gt"'
reject assign '.fns[153].ensures[0].prop.kind.Binary[2].kind.Binary[1].kind.Binary[2].kind.Int="-1"'
reject assign '.fns[153].ensures[0].prop.kind.Binary[2].kind.Binary[2].kind.Call[1][0].kind.View.kind.Local=2'
reject assign '.fns[153].ensures[1].prop.kind.Unsupported=1'
reject assign '.fns[153].ensures[3].prop.kind={"Old":{"kind":{"Local":1}}}'
reject assign-control '.fns[153].ensures[0].prop.kind.Binary[2].kind.Binary[1].kind.Binary[2].kind.Int="65534"'

reject strings '(.fns[]|select(.name.name=="read_string").ensures[0].prop.kind.Match[1][0].pattern.Some.id)=3'
reject lengths '(.types[]|select(.Enum.name.name=="Layout").Enum.variants)+=["Other"]'
reject spans '(.fns[]|select(.name.name=="read_bytes").ensures)=[]'
reject tagged '(.types[]|select(.Struct.name.name=="TaggedSpan").Struct.name.module)="other"'
reject seal '(.fns[]|select(.name.name=="seal").ensures[1].prop.kind.Match[1][0].pattern.Some.ty.Int)="U64"'
reject start '(.spec_fns[]|select(.name.name=="offset").name.module)="other"'
jq -acS '(.fns[]|select(.name.name=="start").ensures[3].prop.kind.Binary[2].kind.Binary[2].kind.Int)="41"' core > changed
"$checker" start changed > out
grep -q '41 : Int' out

# The fixture Core numbers write_word as 75 and write_header as 77.
# Their typed bodies, including the callee operand, are read by the checker.
reject header-body '.fns[77].body[1].kind.Assign.src.Const.Int.value="-1"'
reject header-body '.fns[77].body[0].kind.BoundsCheck.place.local=1'
reject header-body '.fns[77].body[16].kind.While.body[2].kind.BoundsCheck.place.local=0'
reject header-body '.fns[77].body[1].kind.Assign.place.proj[0].Index=2'
reject header-body '.fns[77].body[20].kind.Call.callee.Fn=74'
reject header-body '.fns[77].body[20].kind.Call.args[0].Mut.local=1'
reject header-body '.fns[77].body[13].kind.If.else_block[0].kind.Let.dst=14'
reject header-body '.fns[77].body[16].kind.While.head[0].kind.Let.rv.Binary.op="Le"'
reject header-body '.fns[77].body[28].kind.Return.value={}'
reject word-body '.fns[75].body[1].kind.While.body[8].kind.Let.rv.Binary.rhs.Const.Int.value="2"'
reject word-body '.fns[75].body[1].kind.While.body[5].kind.Let.rv.Cast.wrapping=false'
reject word-body '.fns[75].body[1].kind.While.body[0].kind.Let.rv.Binary.op="Mul"'
reject public '.fns[67].ensures[0].prop.kind.Match[1][0].pattern.Some.ty.Int="U32"'
reject header '.fns[67].ensures[1].prop.kind.Match[1][1].body.kind.Bool=false'
reject word '.fns[75].ensures[2].prop.kind.Forall[0][0].ty="U64"'
reject write_field '(.fns[]|select(.name.module=="payload" and .name.name=="write_field").ensures[0].prop.kind.Match[1][0].pattern.Some.ty.Int)="U64"'
reject write_bytes '.types[9].Enum.variants=["Fixed","Dense","Compact"]'
reject text-write '(.types[]|select(.Struct.name.name=="Text").Struct.name.module)="other"'
reject span-write '(.fns[]|select(.name.name=="put_span").ensures[0].prop.kind.Match[1][1].pattern)="Other"'

changed_term() {
    jq -acS "$2" core > changed
    "$checker" "$1" changed > out
    test "$(shasum -a 256 < out | cut -d ' ' -f 1)" = "$3"
}
changed_term header-body '.fns[77].body[20].kind.Call.args[1].Value.Const.Int.value="24"' \
    0e760042cff2820dc1e7f824b2ec082b06c119d3a32661f2eff0e87253a4d7e8
changed_term header-body '.fns[77].body[16].kind.While.head[0].kind.Let.rv.Binary.rhs.Const.Int.value="15"' \
    3c188ed2330043ee78592c71889af7f2102443e4c23f8c282307676bc5b38df5
changed_term word-body '.fns[75].body[1].kind.While.body[3].kind.Let.rv.Binary.rhs.Const.Int.value="7"' \
    e7277fafdb6ea9269f11220d1558ee5475e93eeaefd88d21fce7424415df7272
changed_term public '.fns[67].ensures[0].prop.kind.Match[1][0].pattern.Some.id=21' \
    9cf1f12bd138029195b44a2cd3ffc1ead75f17ab163b004571a8bc807c9e7c48
changed_term header-body '.fns[77].body[1].kind.Assign.src.Const.Int.value="77"' \
    9d8dacceb36b4c823eb6d3f4024b26e9e1339c43e7732a69b8c1c734cb0fa4f3
echo 'Matched 19 signed outputs, 52 rejected edits and six changed terms'

if [ "${SIGNED_CHECK_LEAN:-0}" = 1 ]; then
    # Check the actual translation against the independent wire definition.
    # For the last edit, prove disagreement at byte zero.
    model="$here/../header_writer_model.lean.inc"
    "$checker" header-body core > original
    sed -e '/^CORE_BODY$/r original' -e '/^CORE_BODY$/d' \
        -e '/^theorem spec_source/,$d' "$model" > Original.lean
    echo 'end Norito.Release.HeaderWriter' >> Original.lean
    sed -e '/^CORE_BODY$/r out' -e '/^CORE_BODY$/d' \
        -e '/^theorem source_effect/,$d' "$model" > Changed.lean
    cat >> Changed.lean <<'LEAN'
example : coreByte 0 40 0 (fun _ => 0) 0 0 = 77 ∧
          wire 0 40 0 (fun _ => 0) 0 0 = 78 := by decide
end Norito.Release.HeaderWriter
LEAN
    lean -j1 -DwarningAsError=true Original.lean
    lean -j1 -DwarningAsError=true Changed.lean
fi
