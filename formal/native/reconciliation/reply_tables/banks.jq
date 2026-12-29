# Small programs with distinct result paths in the two languages.
def lit($n): ["lit",($n|tostring)];
def variable($s): ["var",$s];
def call($f;$args): ["call",$f,$args];
def program($name;$args;$exp): [$name,$args,[["return",$exp]],null];
def shift($c):
  ["if",["==",variable("t"),lit("0b11")],
   call("pairResult";[variable(if $c then "zSRType_RRX" else "SRType_RRX" end),lit(1)]),
   call("pairResult";[variable(if $c then "zSRType_LSR" else "SRType_LSR" end),lit(32)])];
def programs($c):
  [program("DecodeImmShift";["t","amount"];shift($c)),
   program("ConstrainUnpredictable";["kind"];if $c then variable("zConstraint_NONE")
       else call("__UNKNOWN_Constraint";[]) end),
   (variable(if $c then "zFPRounding_POSINF" else "FPRounding_POSINF" end) as $v |
    program("FPDecodeRounding";["bits"];["if",["==",variable("bits"),lit("0b00")],$v,$v])),
   program("FPCR_read";if $c then ["unit"] else [] end;variable("FPCR")),
   program("FPSCR_read";if $c then ["unit"] else [] end;variable("FPCR")),
   program("FPRoundingMode";["data"];call("FPDecodeRounding";[["slice",variable("data"),lit(23),lit(22)]])),
   program("VFPExpandImm";["b","w"];call("Ones";[variable("w")])),
   (["FPOne","FPTwo","FPPointFive"][] as $f |
    program($f;["sign","w"];["if",["==",variable("w"),lit(32)],lit("0x3f800000"),call("Zeros";[variable("w")])]))];
[programs(false),programs(true),
 {"Constraint":["Constraint_NONE","Constraint_UNKNOWN"],"FPRounding":["FPRounding_POSINF"],
  "SRType":["SRType_RRX","SRType_LSR"]}]
