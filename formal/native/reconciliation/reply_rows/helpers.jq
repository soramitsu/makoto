# Repeated helper calls share a rule but retain independent writer records.
def bits($n): [range($n)|((. % 7)+2)];
def arm($key;$n): [range($n)|$key+"_"+tostring];
def tagpairs: map([.,.]);
def pairs($n;$w): [range($n)|[bits($w),bits($w)]];
def signed($b):
  [["asl",["id","byte"],["id","is_unsigned"]],"sail_int",{byte:[5,8]},
   [[$b],["bool",$b],"zis_unsigned = "+$b+"; unit t; zasl_Int(a,x,zis_unsigned);"]];
def pair($inv):
  ["concat",["bit",["id","r"],2],
    (["bit",["id","r"],1]|if $inv then ["not_vec",.] else . end)];
def variants:
  [[["carry"],"uint64_t",{},null],
   [["round_mode",["fpcr"]],"enum zFPRounding",{},null],
   signed("true"),signed("false"),
   [["vfp_imm",["id","b"],["id","datasize"]],"sbits",{ftype:[22,2],b:[13,8]},null],
   [["vfp_imm",["id","b"],["id","esize"]],"sbits",{size:[22,2],b:[5,8]},
    [["shl",["lit","8"],["unsigned",["id","size"]]],["shl",["lit","8"],["unsigned",["id","zsizze"]]]]],
   [["a32_imm",["id","imm"]],"uint64_t",{imm:[0,12]},null],
   [["t32_imm",["concat",["id","a"],["id","b"]]],"uint64_t",{a:[13,4],b:[1,8]},null],
   [["simd_imm",["lit","0b0"],["id","m"],["id","x"]],"uint64_t",{m:[8,4],x:[0,8]},
    "zAdvSIMDExpandImm(a,b,c); if (have_exception) {  goto end_block_exception_12;  } end_block_exception_12: ; return UNIT; }"],
   [["reg_shift",pair(false)],"enum zSRType",{r:[6,4]},null],
   [["fp_rm",pair(true)],"enum zFPRounding",{r:[7,3]},null],
   [["reg_extend",["id","r"]],"enum zExtendType",{r:[13,3]},null],
   [["decode_shift",["id","r"]],"enum zShiftType",{r:[10,2]},null],
   [["rounding",["id","r"]],"enum zFPRounding",{r:[11,2]},null]]
   + [range(10)|[["reg_shift",["id","r"]],"enum zSRType",{r:[.,2]},null]];
def site($i;$cases):
  (if $i<270 then $cases[$i%24]
   elif $i<364 then [["undefined"],"sail_int",{},["undefined"]]
   else [["undefined_enum","zundefined_SRType"],"enum zSRType",{},"SRType"] end)
    as [$s,$type,$fields,$extra] |
  (if $s[0]=="undefined" then ["lit","0"] else $s end) as $c |
  [["zdecode_test_"+($i%236|tostring),($i/236|floor),0,"x","zx","name",$s,$c],
   "name",$s,$c,$type,$fields,$extra];
variants as $cases |
{SRType:arm("SRType";5), ShiftType:arm("ShiftType";4),
 ExtendType:arm("ExtendType";8), FPRounding:arm("FPRounding";5)} as $enums |
pairs(32;64) as $simd |
[[range(372)|site(.;$cases)],$enums,
 {DecodeRegShift:($enums.SRType[:4]|tagpairs),DecodeShift:($enums.ShiftType|tagpairs),
  DecodeRegExtend:($enums.ExtendType|tagpairs),FPDecodeRounding:($enums.FPRounding[:4]|tagpairs),
  FPDecodeRM:($enums.FPRounding[1:]|tagpairs)},
 {A32ExpandImm:pairs(32;32), T32ExpandImm:pairs(32;32),
  VFPExpandImm:([16,32,64]|map([bits(.),bits(.)])),
  AdvSIMDExpandImm1:($simd|.[31]=["reserved","reserved"]),
  AdvSIMDExpandImm0:$simd, AdvSIMDExpandImmblocked:($simd|.[31]=["assertion","assertion"])}]
