#!/bin/sh
# Check the typed benchmark, source control sites and mutation plans
# without an archive. These projected observations make no ARM proof.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/encoder_binding
else
    test "$#" = 1
    bin=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
reject() {
    code=0
    "$bin" "$@" >bad 2>diagnostic || code=$?
    if [ "$code" != 1 ] || [ -s bad ]; then
        echo "unexpected encoder verdict for $* (exit $code)" >&2
        exit 1
    fi
}

jq -n '
  def local($ty): {ghost:false,ty:$ty};
  def function($name): {name:{module:"encoder",name:$name}};
  def step($k): {kind:$k};
  def bind($dst;$rv): step({Let:{dst:$dst,rv:$rv}});
  def call($id;$dst;$args): step({Call:{callee:{Fn:$id},dst:$dst,args:$args,ghost_args:[]}});
  def loan($mode;$id): {($mode):{local:$id,proj:[]}};
  {Int:"Usize"} as $usize | {Option:$usize} as $option | {Slice:{Int:"U8"}} as $bytes |
  {types:[{Enum:{name:{module:"payload",name:"Layout"}, variants:["Fixed","Compact","Dense"]}},
          {Struct:{name:{module:"text",name:"Text"}}}],
   fns:[{name:{module:"main",name:"encode_prepared"}, public:true,
         params:[{local:0,mode:"RefMut"},{local:1,mode:"Ref"},{local:2,mode:"Ref"},{local:3,mode:"Value"}],
         locals:[local($bytes),local($bytes),local({Struct:1}),local($usize),null,null,null,
                 local($option),local($option),local($usize),local($usize)], ret:$usize,
         body:[bind(4;{Variant:{index:1,ty:0}}),
               call(1;5;[{Value:{Copy:4}},{Value:{Copy:3}}]),
               bind(6;{Use:{Move:5}}),
               call(2;null;[loan("Mut";6),loan("Mut";0),loan("Shared";2)]),
               call(3;7;[loan("Shared";6),loan("Mut";0),loan("Shared";1)]),
               bind(8;{Use:{Copy:7}}),
               step({Switch:{scrutinee:{Copy:8},arms:[
                 {pattern:{Some:10},body:[bind(9;{Use:{Copy:10}})]},
                 {pattern:"None",body:[bind(9;{Use:{Const:{Int:{ty:"Usize",value:"0"}}}})]}]}}),
               step({Return:{value:{Copy:9}}})]},
        function("start"),function("write_text"),(function("seal")+{ret:$option})]}
' >program
# The composition host feeds these changed programs back through
# the same checker. Both return arms still produce valid Lean syntax.
"$bin" alter program text >wrong
reject prepared wrong
"$bin" alter program schema >wrong
reject prepared wrong
grep -Fq 'wrong prepared arguments for seal' diagnostic
"$bin" alter program arms >changed
"$bin" return changed >control
grep -Fx '  | some _ => 0' control
grep -Fx '  | none => 1' control
"$bin" alter changed destination >wrong
reject return wrong
grep -Fq 'different prepared seal scrutinee' diagnostic
"$bin" render CHANGED_RETURN "$here/../prepared_seal_controls.lean.inc" control >lean
grep -Fxq '  | none => 1' lean
reject render SOURCE_RETURN "$here/../prepared_seal_controls.lean.inc" control
echo '{"proof_directory":"proofs-stage"}' >receipt
test "$("$bin" archive receipt)" = proofs-stage
echo '{}' >receipt
test "$("$bin" archive receipt)" = .
for directory in ../proofs-bad proofs-a/b /tmp proofs-\\n; do
    printf '{"proof_directory":"%s"}\n' "$directory" >receipt
    reject archive receipt
done
test "$("$bin" prepared program)" = Compact
"$bin" return program >projected
grep -Fx '  | some used => used' projected
grep -Fx '  | none => 0' projected
jq '.fns[0].body[6].kind.Switch.arms |= reverse' program >other
"$bin" return other | cmp projected -
jq '.fns[0].body[6].kind.Switch.arms[0].body[0].kind.Let.rv.Use={Const:{Int:{ty:"Usize",value:"42"}}}' program >other
"$bin" return other | grep -Fx '  | some _ => 42'
for change in \
    '.types[0].Enum.variants[1]="Fixed"' \
    '.fns[0].body[0].kind.Let.rv.Variant.index=2' \
    '.fns[0].body[1].kind.Call.args[1].Value.Copy=2' \
    '.fns[0].body[2].kind.Let.rv.Use.Move=4' \
    '.fns[0].body[3].kind.Call.args[2].Shared.local=1' \
    '.fns[0].body[3].kind.Call.args[0].Mut.proj=[1]' \
    '.fns[0].body[4].kind.Call.ghost_args=[0]' \
    '.fns[0].body[4].kind.Call.args[2].Shared.local=0'
do
    jq "$change" program >wrong
    reject prepared wrong
done
grep -Fq 'wrong prepared arguments for seal' diagnostic
for change in \
    '.fns[0].locals[10].ghost=true' \
    '.fns[0].body[6].kind.Switch.arms[0].pattern.Some=3' \
    '.fns[0].body[6].kind.Switch.arms[1].pattern={Some:10}' \
    '.fns[0].body[6].kind.Switch.arms[1].body[0].kind.Let.dst=10' \
    '.fns[0].body[6].kind.Switch.arms[1].body[0].kind.Let.rv.Use.Const.Int.value="18446744073709551616"' \
    '.fns[0].body[4].kind.Call.dst=8'
do
    jq "$change" program >wrong
    reject return wrong
done
grep -Fq 'different prepared seal scrutinee' diagnostic

# The source edit must hit just the signed forty-byte floor in each routine.
jq '.fns[1].ensures[3].prop.kind.Binary[2].kind.Binary[2].kind={Int:"40"} |
    .fns[3].ensures[1].prop.kind.Match[1][0].body.kind.Binary[2].kind.Let[1].kind={Int:"40"} |
    .fns += [{name:{module:"frame",name:"seal_frame"}}]' program >core
"$bin" start-ids core | jq -e '.[0:2]==[1,2] and .[2].fns[1].ensures[3].prop.kind.Binary[2].kind.Binary[2].kind.Int=="41"' >/dev/null
"$bin" seal-ids core | jq -e '.[0:2]==[3,4] and .[2].fns[3].ensures[1].prop.kind.Match[1][0].body.kind.Binary[2].kind.Let[1].kind.Int=="41"' >/dev/null
"$bin" start-ids core >ids
"$bin" changed ids | jq -e '.fns[1].ensures[3].prop.kind.Binary[2].kind.Binary[2].kind.Int=="41"' >/dev/null
printf '[1,2]' >incomplete
reject changed incomplete
sed 's/"40"/"42"/g' core >wrong
reject start-ids wrong
reject seal-ids wrong

# Only the observed control sites are populated in these byte buffers.
put() { printf '%b' "$3" | dd of="$1" bs=1 seek="$2" conv=notrunc 2>/dev/null; }
dd if=/dev/zero of=start bs=108 count=1 2>/dev/null
put start 16 '\0015\0006\0200\0122'
put start 56 '\0037\0075\0000\0171'
put start 60 '\0037\0241\0001\0270'
put start 72 '\0011\0005\0000\0251'
put start 84 '\0012\0011\0000\0371'
put start 88 '\0011\0141\0000\0071'
put start 92 '\0037\0145\0000\0071'
put start 96 '\0011\0000\0200\0222'
printf 4096 >pc
"$bin" start-code start pc >edits
jq -e 'length==8 and .[0][0].entry_pc==4112 and .[0][1][16]==237 and
    .[7][0].property=="open-field sentinel" and .[7][0].alignment==8' edits >/dev/null
put start 16 '\000'
reject start-code start pc
printf '\001\000\200\322' >callee
printf '\041\000\200\322' >expected
"$bin" child-code callee | cmp - expected
printf '%s' '{"ids":{"frame::seal_frame":4},"entries":{"frame::seal_frame":{"base":4096,"code":[3531603969]}}}' >table
"$bin" child-view callee table >mutant
jq -e --slurpfile original table '.==($original[0]|.entries["frame::seal_frame"].code=[3531604001])' mutant >/dev/null
reject child-view callee mutant
reject child-view expected table
reject child-code expected
cat callee callee >wrong
reject child-code wrong
dd if=/dev/zero of=seal bs=116 count=1 2>/dev/null
put seal 24 '\0010\0140\0100\0071'
put seal 36 '\0037\0005\0000\0261'
put seal 44 '\0001\0000\0200\0322'
put seal 100 '\0000\0000\0000\0224'
jq -n '{pc:2048,child:4096,signed:"old",changed:"new",
        refusal:"namespace SealWriterRefusal\ntheorem outcome",
        projection:"def native (v : Nat) := v",models:[range(8)|"def native (v : Nat) := v"]}' >observation
p=$here/..
"$bin" start observation "$p/frame_primitives.lean.inc" "$p/encoder_start_bits.lean.inc" \
    "$p/encoder_start.lean.inc" "$p/encoder_start_control.lean.inc" >goals
jq -e '(.StartOffset|contains("theorem offsetSource")) and (.StartControls|contains("theorem mismatch7")) and
       (.StartSourceControl|contains("new"))' goals >/dev/null
seal_goals() {
    "$bin" seal observation seal callee "$p/encoder_seal_machine.lean.inc" \
        "$p/encoder_seal_result.lean.inc" "$p/encoder_seal_controls.lean.inc"
}
seal_goals >goals
jq -e '(.controls|length)==5 and .controls[2].pc==2148 and .controls[4].pc==4096 and
       (.SealControls|contains("theorem wrongCallee")) and (.SealDispatch|contains("def targetPC := 4096"))' goals >/dev/null
put seal 0 '\0000\0000\0000\0224'
reject seal observation seal callee "$p/encoder_seal_machine.lean.inc" \
    "$p/encoder_seal_result.lean.inc" "$p/encoder_seal_controls.lean.inc"
# Verify the receipt boundary without an image reader or proof engine.
# Every code slice and both archived SAT receipts must still agree.
hash() { shasum -a 256 < "$1" | cut -d ' ' -f 1; }
mkdir -p job/inputs job/start-folder/bits job/seal-folder/callee
cp program job/program
jq '.fns[2].ensures=[] | .fns[4].ensures=[]' core >job/inputs/core
cat start callee seal callee >job/inputs/image
echo '[[1,4096,0,108],[2,5000,108,4],[3,5100,112,116],[4,5200,228,4]]' >job/ranges
echo '{"core":"library"}' >job/signed
idh=$({ printf 'makoto.core.v1\000'; printf '%s' "$(cat program)"; } | shasum -a 256 | cut -d ' ' -f 1)
jq -n --arg id "sha256:$idh" '{benchmark_program:{benchmark_core:$id,library_core:"library"}}' >job/benchmark
jq -n --arg image "$(hash job/inputs/image)" \
    '{image_sha256:$image,signed:{core:"library"},compiled_modules:{Common:1}}' >job/public
jq --arg h "$(hash job/public)" --arg machine "$(hash callee)" \
    '.source=.signed | del(.signed) | .public_receipt_sha256=$h | .encoder={machine_sha256:$machine}' job/public >job/text
for stage in job/start-folder/bits job/seal-folder/callee; do
    echo 'problem' >"$stage/problem.cnf"
    echo 'proof' >"$stage/refutation.lrat"
done
cnf=$(hash job/start-folder/bits/problem.cnf)
lrat=$(hash job/start-folder/bits/refutation.lrat)
jq --arg cnf "$cnf" --arg proof "$lrat" --arg machine "$(hash start)" --arg id "sha256:$idh" \
   --arg bench "$(hash job/benchmark)" --arg text "$(hash job/text)" \
    '. + {benchmark_core:$id,benchmark_receipt_sha256:$bench,encoder_text_receipt_sha256:$text,
          machine_sha256:$machine,native_equations:{cnf:$cnf,lrat:$proof}}' job/public >job/start
jq --arg machine "$(hash seal)" '. + {machine_sha256:$machine,callee_assertion:.native_equations}' job/start >job/seal
for name in public text start seal; do cp "job/$name" "job/$name-copy"; done
"$bin" admit join job >job/admitted
jq -e '.call_sequence==["encoder::start","encoder::write_text","encoder::seal"]' job/admitted >/dev/null
echo '{"compiled_modules":{"Common":1},"stale_module_control":"test","modules":{"PreparedSeal":"proof","PreparedSealControls":"ctrl"}}' >job/observations
"$bin" complete join job proofs-ok >full
jq -e '.proof_directory=="proofs-ok" and .proof_sha256=="proof" and .control_sha256=="ctrl"' full >/dev/null
jq '.compiled_modules.Common=2' job/observations >bad-observations
mv bad-observations job/observations
reject complete join job proofs-ok
for f in start-copy seal-folder/callee/problem.cnf start-folder/bits/refutation.lrat program inputs/image; do
    cp "job/$f" saved
    printf '\n' >>"job/$f"
    reject admit join job
    mv saved "job/$f"
done
echo 'Checked prepared operands, match arms, source edits, encoder mutations and receipt controls.'
