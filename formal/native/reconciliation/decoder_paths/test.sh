#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/decoder_paths
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"

reject() {
    if "$checker" "$@" > out 2> err || [ -s out ]; then
        echo "accepted $*" >&2
        exit 1
    fi
    grep -qx "invalid decoder paths" err
}

config="$here/../inner_events/events.json"
# Each tuple retains the two event names, original read positions, both
# lexical paths and the term supplied by predicate reconstruction.
jq -nc '
 def yes: ["num",1];
 def single($k;$v;$y;$x): [$k,$v,1,[],$k,$y,7,[],[yes,[],$x]];
 def asserted($a;$b;$term): ["assert","false",2,$a,"assert","zcheck",8,$b,
    [yes,[],[$term,"zout = sail_assert(zcheck, \"src/demo.sail:1\");"]]];
 def invoke($a;$b;$test): ["call","execute_demo()",3,$a,"call","zexecute_demo(UNIT);",9,$b,$test];
 [[["VL","128"],2,true]] as $a |
 [["ztest",4,true]] as $b |
 [[["VL","128"],2,false], [["VL","256"],2,true]] as $c |
 [["ztest",4,false],["zalt",7,true]] as $d |
 [["zdecode_demo","}\n",null,[["Undefined","","src/demo.sail:3",0]],
     [single("Undefined";"";"";null),
      single("EndOfInstruction";"EndOfInstruction()";"zEndOfInstruction(UNIT);";null),
      single("Unreachable";"Unreachable()";"zUnreachable(UNIT);";null),
      single("SetBTypeCompatible";"SetBTypeCompatible(true)";"zSetBTypeCompatible(true);";["true",null,null]),
      single("CheckMOPSEnabled";"CheckMOPSEnabled()";"zCheckMOPSEnabled(UNIT);";null),
      asserted([];[];["num",0]),
      invoke([["ConditionPassed()",2,true]];[["zgate",3,true]];["condition"])],[],[]],
  ["zdecode_modes","_ => ()\n}\n",[1,false,2,[[["VL",128,true]],[["VL",128,false],["VL",256,true]]]],[],
   [asserted($a;$b;["num",0]),invoke($a;$b;null),invoke($c;$d;null),
    (asserted([];[];["num",0]) | .[2]=4 | .[6]=11)],[[0,0]],[1]]]' > sample
"$checker" rows sample "$config" > rows
jq -nc --slurpfile rows rows '[["zdecode_demo","zdecode_modes"],$rows[0],[["num",1],["num",0]]]' > inputs
"$checker" table inputs > table

# Independent rows and the canonical projection of the original event table.
test "$(shasum -a 256 rows|cut -d' ' -f1)" = 600d8318442a5b5abcefd9e0fba3b76d74f6d876c6ec12816e93e1d437c9cae7
test "$(jq -cS . table|shasum -a 256|cut -d' ' -f1)" = e713629b7913b589e2fd7b0d4964d17cef532027420d72897131704617163541
for edit in \
    '.[0][4][0][4]="See"' \
    '.[0][3][0][1]="changed"' \
    '.[0][4][1][5]="zEndOfInstruction(false);"' \
    '.[0][4][2][1]="Unreachable(1)"' \
    '.[0][4][3][1]="SetBTypeCompatible(false)"' \
    '.[0][4][4][0]="Other" | .[0][4][4][4]="Other"' \
    '.[0][4][6][8]=["num",0]' \
    '.[0][1]="unhandled()\n"' \
    '.[1][2][0]=0' \
    '.[1][2][1]=true' \
    '.[1][2][3][0][0][1]=256' \
    '.[1][4][0][7]=[]' \
    '.[1][4][3][1]="true"' \
    '.[1][4][0][8][2][1]="missing span"'
do
    jq -c "$edit" sample > changed
    reject rows changed "$config"
done
reject all sample "$config"
jq 'del(.[2][1])' inputs > incomplete
reject table incomplete

# Helper effects are pinned to source line numbers and to their C exits.
cat > text <<'SAIL'
type is_VL('vl : Int) -> Bool = ('vl in {128, 256, 512, 1024, 2048})
function EndOfInstruction () = {
    throw(Error_ExceptionTaken())
}
function Unreachable () = {
    assert(false)
}
function SetBTypeCompatible x = {
    BTypeCompatible = x
}
SAIL
jq -nr '"\n"*51+"throw(Error_ExceptionTaken())"' > builtins
jq -nr '"\n"*4095+"assert(false)"' > base
cat > helpers <<'JSON'
[[[["ExceptionTaken","","src/builtins.sail:52.4-52.33",0]],[]],
 "zError_ExceptionTaken(&zt, UNIT);",
 "unit zUnreachable(unit zarg) { __label__ end_function_1, end_block_exception_2; unit zret; zret = sail_assert(false, \"src/v8_base.sail:4096.16-4096.17\"); end_function_1: ; return zret; end_block_exception_2: ; return UNIT; }",
 "unit zSetBTypeCompatible(bool zx) { __label__ end_function_3, end_block_exception_4; unit zret; zBTypeCompatible = zx; zret = UNIT; end_function_3: ; return zret; end_block_exception_4: ; return UNIT; }"]
JSON
"$checker" special helpers text builtins base > verified
grep -qx ok verified
for pair in 'ExceptionTaken/Undefined' '4096/4081' 'zBTypeCompatible = zx/zBTypeCompatible = false'; do
    sed "s/$pair/g" helpers > changed
    reject special changed text builtins base
done
echo 'Checked ordered events, selector fallbacks, helper effects and nineteen invalid inputs.'
