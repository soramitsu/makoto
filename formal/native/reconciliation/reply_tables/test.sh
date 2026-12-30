#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/reply_tables
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"

reject() {
    jq -c "$2" "$1" > changed
    if "$checker" "$1" changed > out 2> err || [ -s out ]; then
        echo "accepted $2" >&2
        exit 1
    fi
    grep -qx "invalid reply programs" err
}

jq -nc -f "$here/masks.jq" > masks
"$checker" masks masks > report
jq -e '.cases == {"pair":23360,"undefined":1216,"assertion":8192} and
       .digest == "a95fd32d7a2a6f50260d83a7e174b90ce49cd968278d86083ecde17effd2f0e2" and
       .source_steps == 163748 and .c_steps == 205100' report >/dev/null
jq -nc -f "$here/banks.jq" > banks
"$checker" banks banks > tables
jq -e '.[0]==.[1] and (.[0].shifts|length)==128 and .[0].constraints==[0,0,0,0,0] and
       (.[0].constants|length)==18 and .[0].rounding==[0,0,0,0] and (.[0].vfp|length)==768' tables >/dev/null
for i in 0 1 2 3 4 5 6 7; do
    case "$i" in 6|7) file=masks ;; *) file=banks ;; esac
    jq -c --argjson i "$i" '[$i,.[if $i<=3 or $i==7 then 1 else 0 end]]' "$file" > probe
    test "$("$checker" probe probe)" = true
done
reject masks 'walk(if type=="string" and .=="ROR" then "LSL" else . end)'
reject masks 'walk(if type=="string" and .=="have_exception" then "lost" else . end)'
reject masks 'walk(if type=="string" and .=="current_exception" then "wrong" else . end)'
reject masks '.[1][0][2][-1][1] = 0'
reject masks '.[0][0][2][1][2][0][1][1] = "unknown"'
reject masks '.[0][0][2][6][2] = ["var","r"]'
reject masks '.[1][0][2][0][2][2][2] = ["var","false"]'
reject banks '.[1][0][2][0][1][2][2][1] = ["lit","31"]'
reject banks '.[1][0][2][0][1][2][2][0][1] = "zSRType_OTHER"'
reject banks '.[1][1][2][0][1][1] = "zConstraint_UNKNOWN"'
reject banks '.[0][6][2][0][1] = ["lit","0b0"]'
reject banks '.[0][5][2][0][1][2][0] = ["slice",["var","data"],["lit","24"],["lit","23"]]'
reject banks '.[0][0][2][0][1] = ["var","uninitialized"]'

jq -nc '[["DecodeImmShift","return((shift_t, shift_n))",false],
         ["DecodeBitMasks","throw(Error_Undefined())",false],
         ["DecodeBitMasks","&((&tmp)->ztup1)",true],
         ["FPSCR_read__1",("r.bits[7] = b;" * 5),false]]' > prepare
"$checker" prepare prepare > adapted
jq -e '.==["return(pairResult(shift_t, shift_n))","raiseUndefined()","&secondOuttmp",
           ("r = storeBits(r, 7, 7, b);" * 5)]' adapted >/dev/null
reject prepare '.[0][1] += "storeBits"'
reject prepare '.[1][1] += "raiseUndefined"'
reject prepare '.[3][1] = "r.bits[7] = b;"'
jq -nc --slurpfile cfg "$here/programs.json" '[
   {FPOne:"Ones(E - 1)",VFPExpandImm:"[imm8[7]]",DecodeBitMasks:"ROR(welem, r)"},
   {DecodeImmShift:"zSRType_RRX INT64_C(32)",FPDecodeRounding:"zFPRounding_POSINF",
    undefined_Constraint:"zConstraint_NONE",DecodeBitMasks:"have_exception = true"},
   $cfg[0].controls]' > mutations
"$checker" mutations mutations > changed
jq -e 'length==8 and .[6]=="ROR(welem, 0)" and .[7]=="have_exception = false"' changed >/dev/null
reject mutations '.[0].FPOne = ""'
echo 'Checked both helper banks, eight probes, and three results for each of 32,768 mask inputs.'

# Bind the helper set and reject a changed upper-bit policy or register body.
jq -c '[.shared+(.fixed|keys),.fixed]' "$here/counts.json" > metadata
jq -r '
    "function ConstrainUnpredictableBool which = {\n    return(__UNKNOWN_boolean())\n}",
    "function __UNKNOWN_boolean() : unit -> bool = undefined",
    (.shared[] | "function "+.+" x = {\n  return(x)\n}"),
    (.fixed[] | sub(" = \\{ ";" = {\n  ") | sub(" \\}$";"\n}"))
' "$here/counts.json" > source
"$checker" count-source metadata source > bound
jq -e 'length == 20 and (.X_read | contains("Zeros(width)"))' bound > /dev/null
for edit in 's/__UNKNOWN_boolean()/false/g' 's/Zeros(width)/Ones(width)/'; do
    sed "$edit" source > changed
    if "$checker" count-source metadata changed > out 2> err || [ -s out ]; then
        echo "accepted $edit" >&2
        exit 1
    fi
    grep -qx "invalid reply programs" err
done
echo '[["FloorPow2","while_x",true],["SignedSatQ","2 ^ (N - 1)",false]]' > count-prepare
"$checker" count-prepare count-prepare > adapted
jq -e '. == ["for_start_x","pow2(N - 1)"]' adapted >/dev/null
reject count-prepare '.[0][1] += "for_start_y"'

jq -nc -f "$here/counts.jq" > counts
"$checker" counts counts > results
jq -e '.[1] == {lanes:1860,flags:40,sail:1730,c:5123} and
       (.[0]|length)==20 and all(.[0][]; .[2]==([[0,0],[1,1]]+[range(30)|[0,0]]))' results >/dev/null
reject counts '.[1][0][2][1][1][1] = "2"'
reject counts '.[1][1][2][2][1][1] = "sail_unsigned"'
reject counts '.[1][2][2][2][1][1] = "zero_extend"'
reject counts '.[1][3][2][2][2][0] = "<"'
reject counts '.[1][5][2][0][1][2][3] = ["var","data"]'
reject counts '.[1][6][2][0][1][2][2][0][1] = "7"'
reject counts '.[1][8][2][0][1][1] = "eq_int"'
reject counts '.[1][10][2][0][1][2][0][1] = "z_P"'
reject counts '.[1][11][2][0][1][2][1][1] = "z_Z"'
echo 'Checked SVE count helpers, 1,860 lanes, 40 flag cases and 12 rejects.'

# Fixed hashes came from the independent symbolic interpreter.
jq -nc -f "$here/scalars.jq" > scalar
jq -c .helpers scalar > scalar-helpers
"$checker" scalar-helpers scalar-helpers > abstract
jq -cS . abstract > sorted
test "$(shasum -a 256 sorted | cut -c1-64)" = a90a068737d8226ad4485b81fc34cea6b5e83a19cb842426dffd66a7d58cec0b
for side in sail c; do
    jq -c ".$side" scalar > scalar-bank
    "$checker" scalar-bank scalar-bank > "$side.bank"
done
cmp sail.bank c.bank
jq -cS . c.bank > sorted
test "$(shasum -a 256 sorted | cut -c1-64)" = f4461da0c81ff8c04859e3807b5e3f1ea09126d1909b1bba2999b0134664bd00

bad_route() {
    jq -c "$2" "$1" > changed
    if "$checker" "$1" changed > out 2> err || [ -s out ]; then
        echo "accepted $2" >&2
        exit 1
    fi
    grep -Fxq "$3" err
}
bad_route scalar-helpers '.[1][2][2][0][1][0]="<"' 'saturation comparison SignedSatQ'
bad_route scalar-helpers '.[1][6][2][2][1][0]=">="' 'saturation comparison ZeroUnsignedSatQ'
bad_route scalar-helpers '.[1][1][2][0][1][2][1]="30"' 'X routing'
bad_route scalar-bank 'walk(if type=="string" and .=="zR13" then "zR12" else . end)' \
    "read ('R_read', 13, 32, False, False)"
bad_route scalar-bank '.[1][0][2][0][1][1][2][1][1]="31"' \
    "read ('R_read', 0, 32, False, False)"
bad_route scalar-bank '.[1][4][2][0][2][0][1][0][1]="zR1"' \
    "write ('R_set', 0, 32, False, False)"

jq -c .sail scalar > scalar-bank
bad_route scalar-bank '.[1][-1][2][0][2][0][1][0][1][1]="14"' \
    "read ('R_read', 13, 32, False, False)"

jq -nc '[["X_set","_R(n) = ZeroExtend(value_name, 64)",false],
    ["Rmode_set","_R(n, 31, 0) = value_name",false],
    ["ZeroUnsignedSatQ","Zeros()",false]]' > scalar-prepare
"$checker" scalar-prepare scalar-prepare > result
jq -e '. == ["emit(n, ZeroExtend(value_name, 64))","emitBits(n, 31, 0, value_name)","Zeros()"]' result >/dev/null
reject scalar-prepare '.[0][1] += "replaceField"'
reject scalar-prepare '.[1][1] += "emit"'

# Bind the same physical dispatch and compiler temporaries as full replay.
jq -c '.registers' "$here/scalars.json" > registers
jq -r '
    def branches($name;$args;$tail):
      "function "+$name+"("+$args+") = {\n  match n { " +
      ([range(31) | (if . == 30 then "_" else tostring end) + " => R" + tostring + $tail] | join(", ")) + " }\n}";
    "let M32_User : bits(5) = 0b10000", "let M32_Monitor : bits(5) = 0b10110",
    (.helpers+.registers | unique[] | if .=="RBankSelect"
     then "function RBankSelect (mode, usr, fiq, irq, svc, abt, und, hyp) = {\n match mode { ? if ? == M32_User => usr, _ => fiq }\n}"
     else "function "+.+" x = {\n return(x)\n}" end),
    branches("read_gpr";"n";""), branches("write_gpr";"n, v";" = v"),
    branches("write_gpr_bits";"n, hi, lo, v";"[hi .. lo] = v"),
    "$else\nval get_R : int\nfunction get_R(n) = read_gpr(n) val set_R : unit",
    "function set_R(n, v) = write_gpr(n, v) val set_R_bits : unit",
    "function set_R_bits(n, hi, lo, v) = { write_gpr_bits(n, hi, lo, v) }",
    "$endif overload _R = {get_R, set_R, set_R_bits}"
' "$here/scalars.json" > base
printf '%s\n' 'zgsz8 = UINT64_C(0b10000); zM32_User = zgsz8;' \
             'zgsz9 = UINT64_C(0b10110); zM32_Monitor = zgsz9;' > modes
"$checker" register-source registers base modes > bound
jq -e 'length==8 and (.RBankSelect|contains("M32_User"))' bound >/dev/null
jq -c '.helpers' "$here/scalars.json" > helpers
"$checker" scalar-source helpers base > bound
jq -e 'length==7 and has("SignedSatQ")' bound >/dev/null
for edit in 's/ => R13/ => R14/' 's/User => usr/User => fiq/' 's/= read_gpr(n)/= read_gpr(0)/'; do
    sed "$edit" base > changed
    if "$checker" register-source registers changed modes > out 2> err || [ -s out ]; then exit 1; fi
done
sed 's/User = zgsz8/User = zgsz9/' modes > changed
if "$checker" register-source registers base changed > out 2> err || [ -s out ]; then exit 1; fi
echo 'Checked 528 saturation paths, 192 abstract routes and 312 physical register routes.'

jq -cn -f "$here/wires.jq" > wires
"$checker" carry wires > pairs
jq -e '.[0]==[128,128] and (.[1]|length)==4 and
       .[1][1][2][0][0]==[([range(2;9)]+[range(25)|0]),[1]] and
       .[1][3][2][31][1][1]==[2]' pairs >/dev/null
"$checker" shifts wires > shifts
jq -e '.[0]==.[1] and (.[0][0]|length)==256 and .[0][4][1]==[range(2;35)] and
       ([.[0][][]|select(.!=[])]|length)==1025' shifts >/dev/null
"$checker" immediates wires > immediates
jq -e '.[2]==[4266,2775] and .[0].DecodeRegShift[0]==["SRType_LSL","SRType_LSL"] and
       .[1].VFPExpandImm[0][1][:8]==[-2,-3,-4,-5,-6,-7,-8,-9] and
       .[1].AdvSIMDExpandImmblocked[31]==["assertion","assertion"] and
       .[1].AdvSIMDExpandImm1[31]==["reserved","reserved"] and
       (.[1].AdvSIMDExpandImm0[31][0]|length)==64' immediates >/dev/null

reject_wire() {
    jq -c "$2" wires > changed
    if "$checker" "$1" changed > out 2> err || [ -s out ]; then
        echo "accepted $1 $2" >&2
        exit 1
    fi
    grep -Fxq "$3" err
}
reject_wire carry '.[1][0][2][0][1][2]=["lit","0b0"]' 'different tuple A32ExpandImm_C'
reject_wire shifts '.[0][2][2][1][1][2]=["lit","0b0"]' 'different shift'
reject_wire shifts '.[0][3][2]|=.[1:]' 'invalid reply programs'
reject_wire immediates '.[1][6][2][0][1][1]="zShiftType_LSL"' 'different DecodeShift'
reject_wire immediates '.[0][11][2][0][1][3][1]="UInt"' 'signed byte'
reject_wire immediates '.[0][15][2][0][1]=["var","true"]' 'different A64 support'
reject_wire immediates '.[1][16][2][0][2][0][2][1][1]=["var","false"]' \
    'exception did not reach the dummy return'
reject_wire immediates '.[0][18][2][0][1][2][0][3][1]="21"' \
    'control or integer conversion depends on symbolic data'
echo 'Checked symbolic immediate, carry and shift domains and rejected eight edits.'

# Every configured immediate edit must alter just its first occurrence.
jq -c '
  def bodies($side):
    map(select(.[1] == $side)) | group_by(.[2]) |
    map({key:.[0][2],value:map(.[3]+" "+.[3])|join(" ")}) | from_entries;
  [bodies(0),bodies(1),.]' "$here/immediate_edits.json" > immediate-edits
"$checker" immediate-edits immediate-edits > changed
jq -e --slurpfile input immediate-edits '
  . as $changed | length == 26 and all(range(26); . as $i | $input[0][2][$i] as $rule | ($changed[$i] | contains($rule[4]+" "+$rule[3])))
' changed >/dev/null
reject immediate-edits '.[2] |= .[1:]'
reject immediate-edits '.[0].DecodeRegShift = ""'
