# Synthetic definitions with separate generated-code names and widths.
def v($x): ["var",$x];
def n($x): ["lit",($x|tostring)];
def call($f;$args): ["call",$f,$args];
def ret($x): ["return",$x];
def body($f;$args;$code): [$f,$args,$code,null];
def fn($f;$args;$expr): body($f;$args;[ret($expr)]);
def low($x;$hi): ["slice",$x,n($hi),n(0)];
def widen($value;$width): call("ZeroExtend";[$value,$width]);
def programs($c):
    (if $c then "z" else "" end) as $z |
    (if $c then ["u"] else [] end) as $empty |
    (if $c then [v("UNIT")] else [] end) as $unit |
    (if $c then low(v("x");11) else v("x") end) as $imm |
    (if $c then low(v("x");7) else v("x") end) as $byte |
    (if $c then low(v("carry");0) else v("carry") end) as $flag |
    (if $c then "zPSTATE.znRW" else "PSTATE.nRW" end) as $mode |
    (if $c then
        [["eval",call("zReservedEncoding";$unit)],
         ["if",v("have_exception"),[ret(call("UINT64_C";[n("0xdeadc0de")]))],[]]]
     else [["eval",call("ReservedEncoding";[])]] end) as $reserved |
    ["x","t","amount","carry"] as $args |
    [["if",["==",v("t"),v($z+"SRType_RRX")],
        [["eval",call("assert";[["==",v("amount"),n(1)]])]],[]]] as $guard |
    [
      fn("A32ExpandImm_C";["x","carry"];["pair",widen($imm;n(32)),$flag]),
      fn("T32ExpandImm_C";["x","carry"];["pair",widen(low($imm;6);n(32)),low($imm;0)]),
      body("Shift_C";$args;$guard+[ret(["pair",v("x"),$flag])]),
      body("Shift";$args;$guard+[ret(v("x"))]),
      fn("DecodeShiftKind";["k"];reduce ["LSL","LSR","ASR","ROR"][] as $kind (v("false");
         ["|",.,["==",v("k"),v($z+"SRType_"+$kind)]])),
      fn("DecodeRegShift";["x"];v($z+"SRType_LSL")),
      fn("DecodeShift";["x"];v($z+"ShiftType_LSR")),
      fn("DecodeRegExtend";["x"];v($z+"ExtendType_UXTB")),
      fn("FPDecodeRM";["x"];v($z+"FPRounding_ZERO")),
      fn("FPDecodeRounding";["x"];["if",["==",v("x"),n("0b10")],
         v($z+"FPRounding_ZERO"),v($z+"FPRounding_POSINF")]),
      fn("undefined_SRType";$empty;v($z+"SRType_LSL")),
      fn("asl_Int";["x","u"];["if",v("u"),call("UInt";[v("x")]),call("SInt";[v("x")])]),
      fn("A32ExpandImm";["x"];widen($imm;n(32))),
      fn("T32ExpandImm";["x"];widen(low($imm;6);n(32))),
      fn("VFPExpandImm";["x","width"];widen(call("not_vec";[$byte]);v("width"))),
      fn("HaveAArch64";$empty;reduce range(4) as $i (v("false");
          ["|",.,call($z+"IsFeatureImplemented";[v($z+"FEAT_AA64EL"+($i|tostring))])])),
      body("AdvSIMDExpandImm";["op","cm","x"];
          [["if",["&",["==",v("op"),n("0b1")],["==",v("cm"),n("0xf")]],
             [["if",["==",v($mode),n("0b1")],$reserved,
                        [["eval",call("assert";[call($z+"HaveAArch64";$unit)])]]]],[]],
           ret(widen($byte;n(64)))]),
      fn("FPCR_read";$empty;v($z+"FPCR")),
      fn("FPRoundingMode";["x"];call($z+"FPDecodeRounding";[["slice",v("x"),n(23),n(22)]]))
    ];
[programs(false),programs(true)]
