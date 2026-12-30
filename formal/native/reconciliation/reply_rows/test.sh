#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/reply_rows
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"

reject() {
    if "$checker" "$@" > out 2> err || [ -s out ]; then
        echo "accepted $*" >&2
        exit 1
    fi
    grep -qx "invalid reply sites" err
}

# A small source file exercises declaration boundaries and enum order.
config="$here/../reply_tables/programs.json"
jq -sc '[.[0].both + ["DecodeBitMasks"],.[1]]' "$config" "$here/primitives.json" > names
jq -r '.[0][] | "function \(.) x = {\n    x\n}"' names > defs
cat defs > base
cat >> base <<'SAIL'
enum Constraint = {
    Constraint_NONE,
    Constraint_UNKNOWN}
enum SRType = {SRType_LSL, SRType_RRX}
enum FPRounding = {FPRounding_ZERO}
bitfield FPCRType : bits(64) =
    { RMode : 23..22, Other : 0 }
SAIL
jq -r '.[1][]' names > helpers
cat base helpers > full
cat > model <<'MODEL'
enum zConstraint { zConstraint_NONE, zConstraint_UNKNOWN };
enum zSRType { zSRType_LSL, zSRType_RRX };
enum zFPRounding { zFPRounding_ZERO };
MODEL
"$checker" sources names base defs full model > bodies
jq -e '((.[0] | length)==14) and (.[1].SRType==["SRType_LSL","SRType_RRX"])' bodies > /dev/null
cat base defs > twice
reject sources names twice defs full model
sed 's/23\.\.22/24..23/' full > moved
reject sources names base defs moved model
sed 's/sail_zeros/sail_ones/' full > bad
reject sources names base defs bad model
sed 's/zSRType_LSL, zSRType_RRX/zSRType_RRX, zSRType_LSL/' model > reordered
reject sources names base defs full reordered
cat model model > duplicate
reject sources names base defs full duplicate

# Six supported domains, one deferred carry, and one helper-free argument.
jq -c '
.requests as $r |
[["reply","first_shift_tuple",["field",0,2],["slice",0,5,["join",3,["field",3,2],["field",0,3]]]],
 ["reply",$r[0]],
 ["reply","half",["bits",1,0],["shl",["num",8],["field",22,2]]],
 ["reply","round_mode",["reply","fpcr"]],
 ["reply","vfp_imm",["bits",8,0],["num",16]],
 ["reply","first_bitmasks",["field",4,1],["field",10,6],["field",2,6],["num",0],["num",64]],
 ["reply","first_a32_carry"],["num",0]] as $terms |
[["first_shift_tuple"],[$r[0]],["half"],["fpcr","round_mode"],["vfp_imm"],
 ["first_bitmasks"],["first_a32_carry"],[]] as $keys |
[($terms | map([true,["integer"],["plain",.],[]])),
 [range(8) as $i | range([107,276,40,93,4,30,34,1][$i]) |
    ["d",$i,.,"x","y",$i,$keys[$i]+["ConditionPassed"],[]]],
 $keys,$r]' "$config" > sample
"$checker" sites sample > sites
jq -nc --slurpfile sites sites --slurpfile config "$config" '
  {shifts:[range(128)|[0,.%32]],constraints:[0,0,0,0,0],constants:[range(18)],
   rounding:[range(4)],vfp:[range(768)]} as $b |
  [[$b,$b],$sites[0],2,$config[0].requests]' > render
template="$here/ExecutionRepliesRows.lean.in"
"$checker" render render "$template" > proof
# Golden bytes were projected independently by the original reader.
test "$(shasum -a 256 sites | cut -d' ' -f1)" = 3414436f6fe3efb0d23830cabef73dd78ce17ef14ca8ca7c03c50fbc7776f8c3
test "$(shasum -a 256 proof | cut -d' ' -f1)" = 15cd5093d221715c211b091b2078d0b94b06ff2bcc0547cab5d1f7252db66eff
for edit in \
    '.[1][1]=.[1][0]' \
    '.[1][0][6]|=.[0:1]' \
    '.[0][0][2][1][2][1]=31' \
    '.[0][0][2][1][3][3][1]=4' \
    '.[0][1][2][1][2]=0' \
    '.[0][2][2][1][2][2]=2' \
    '.[0][3][2][1]=["reply","fpcr"]' \
    '.[0][4][2][1][3][1]=8' \
    '.[0][5][2][1][5][1]=2' \
    'del(.[1][0])'
do
    jq -c "$edit" sample > changed
    reject sites changed
done
jq -c 'del(.[0][0].shifts[0])' render > changed
reject render changed "$template"
sed 's/@SITES@/missing/' "$template" > broken
reject render render broken
echo 'Checked primitive declarations, 550 synthetic argument positions, Lean bytes and 17 rejections.'

# The original carry reader independently checked these 34 histories,
# assembled their proof source and constructed this synthetic ABI driver.
jq -cn -f "$here/carry.jq" > bindings
"$checker" carry-sites bindings > paired
test "$(shasum -a 256 paired | cut -d' ' -f1)" = fc6021c128f52283a20f62b1291c5eb395e56d70f4586cc8ed0c56dcca074c74
for edit in '.[0][0][5]=30' '.[0][1][7][1][0]=88' '.[0][2][6]|=reverse' \
    '.[1][0][7][2][0]="second"' '.[1][1][6][2][1][1][1]="imm13"' \
    '.[1][4]=.[1][3]' '.[2][27][1][1][1]=32' '.[2][30][3][0][1][2][1]=7'; do
    jq -c "$edit" bindings > changed
    reject carry-sites changed
done
jq -nc --slurpfile sites paired '[$sites[0],
    [range(2) as $t | range(2) as $ci | [$t,$ci,[range(32) as $i |
      [([range(2;9)]+[$t,$i%2]+[range(23)|0]),[$ci]] as $row | [$row,$row]]]]]' > tables
"$checker" carry-render tables "$here/CarryRows.lean.in" > module
test "$(shasum -a 256 module | cut -d' ' -f1)" = 69876bd2454836e9a1b4ecf1c2e50ef06554011216322389de8c0768b73fe578
for edit in '.[1][0][2][0][0][0][0]=9' '.[1][2][1]=1' '.[0][0][0]="bad name"'; do
    jq -c "$edit" tables > changed
    reject carry-render changed "$here/CarryRows.lean.in"
done

{ echo; sed -n '5,10p' "$here/carry.c.in"; } > model
echo '/* synthetic ABI */' > abi
"$checker" carry-c model abi "$here/carry.c.in" > carry.c
test "$(shasum -a 256 carry.c | cut -d' ' -f1)" = 60efa481ce66d15f660df9ea21aed70ff52cebd73d889b420c587513a38fbbe7
sed 's/ztup1/ztup2/' model > changed
reject carry-c changed abi "$here/carry.c.in"

for i in 0 1; do
    jq -c --argjson i "$i" '
      [(if $i==0 then "(imm32, carry) = A32ExpandImm_C(imm12, PSTATE.C);"
        else "(imm32, carry) = T32ExpandImm_C((i @ imm3) @ imm8, PSTATE.C);" end),
       ("prefix "+.[$i]+"goto finish_match;"),($i==1)]' "$here/carry_blocks.json" > transfer
    "$checker" carry-transfer transfer "$here/carry_blocks.json" > result
    jq -e '.[0]==.[1]' result >/dev/null
    sed 's/imm32, carry/carry, imm32/' transfer > changed
    if "$checker" carry-transfer changed "$here/carry_blocks.json" > out 2> err || [ -s out ]; then
        echo 'accepted swapped transfer' >&2
        exit 1
    fi
    grep -qx 'different expansion' err
done
echo 'Matched 17 carry sites, both generated sources and two transfers. Refused 14 edits.'

jq -c '.immediate' "$config" > immediate
jq -r '.[] | "function "+.+" x = {\n    x\n}"' immediate > immediate.sail
cat >> immediate.sail <<'SAIL'
function Zeros(n) = sail_zeros(n)
function Ones(n) = sail_ones(n)
function ReservedEncoding() = throw(Error_ReservedEncoding())
function __UNKNOWN_integer() : unit -> int = undefined
bitfield FPCRType : bits(64) =
    { RMode : 23..22, Other : 0 }
enum SRType = {SRType_LSL, SRType_LSR, SRType_ASR, SRType_ROR, SRType_RRX}
enum ShiftType = {ShiftType_LSL, ShiftType_ASR}
enum ExtendType = {ExtendType_UXTB}
enum FPRounding = {FPRounding_ZERO}
SAIL
cat > immediate.c <<'C'
enum zSRType { zSRType_LSL, zSRType_LSR, zSRType_ASR, zSRType_ROR, zSRType_RRX };
enum zShiftType { zShiftType_LSL, zShiftType_ASR };
enum zExtendType { zExtendType_UXTB };
enum zFPRounding { zFPRounding_ZERO };
C
"$checker" helper-sources immediate immediate.sail immediate.c > selected
jq -e '(.[0]|length)==19 and .[1].SRType[0]=="SRType_LSL" and (.[1]|length)==4' selected >/dev/null
sed 's/23\.\.22/24..23/' immediate.sail > changed
reject helper-sources immediate changed immediate.c
sed 's/zSRType_LSL/zSRType_ASR/' immediate.c > changed
reject helper-sources immediate immediate.sail changed
cat immediate.sail immediate.sail > changed
reject helper-sources immediate changed immediate.c

jq -nc -f "$here/helpers.jq" > helper-inputs
"$checker" helper-render helper-inputs "$here/HelperRows.lean.in" > module
jq -e 'map(length)[:3]==[372,270,102] and (.[0]|unique|length)==26' module >/dev/null
jq -jr '.[3]' module > HelperRows.lean
test "$(shasum -a 256 HelperRows.lean | cut -d' ' -f1)" = 6c5206ce0b49a555eebb7f3df288b03bfb2476cc3acf214c70cba4b27259b457
for edit in '.[0][0][0][7]=["lit","1"]' '.[0][1][4]="uint64_t"' \
            '.[0][2][6][1][1]="false"' '.[0][5][6][0][1][1]="9"' \
            '.[0][6][5].imm=[31,12]' '.[0][8][6]|=sub("goto end";"goto other")' \
            '.[0][9][5].r=[6,2]' '.[0][364][6]="ShiftType"' \
            '.[0][1][0][0]=.[0][0][0][0]' '.[0]|=.[1:]' \
            '.[2].DecodeShift[0][1]="missing"' '.[3].VFPExpandImm[0][0][0]=19'; do
    jq -c "$edit" helper-inputs > changed
    reject helper-render changed "$here/HelperRows.lean.in"
done
for mode in fixed scalable; do
    jq -c --arg mode "$mode" '
      (if $mode=="fixed" then 0 else 1 end) as $i |
      [.[$i], ((.[$i+2]|sub("@";"src/instrs64_sve.sail:23461.8-23461.32")) +
                "\nend_block_exception_1: ;\nreturn UNIT;\n}")]' "$here/width_blocks.json" > width
    "$checker" "helper-$mode" width "$here/width_blocks.json" > block
    jq -e '.[0]|contains("goto end_block_exception_1;")' block >/dev/null
    for edit in '.[0]=""' '.[1]|=sub("goto end";"goto changed")'; do
        jq -c "$edit" width > changed
        if "$checker" "helper-$mode" changed "$here/width_blocks.json" > out 2> err || [ -s out ]; then
            echo "accepted changed $mode width" >&2
            exit 1
        fi
        grep -q '^source width' err
    done
done
echo 'Matched 372 helper rules, 270 fixed and 102 choice positions and Lean bytes. Refused 19 edits.'
