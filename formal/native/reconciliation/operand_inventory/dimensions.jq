# One synthetic decoder of each form. All identifiers, scratch names and
# label numbers are local to this fixture. The input order is the same as
# the typed call reader's, including the separately parsed C call list.
def v($name): ["var",$name];
def ref($name): ["ref",$name];
def call($name;$args): ["call",$name,$args];
def put($name;$x): ["assign",$name,$x,false];
def decl($name;$ty): ["declare",$name,$ty];
def int($name): decl($name;"int64_t");
def lit($n): call("INT64_C";[["lit",$n|tostring]]);
def jump($n): ["jump",$n];
def effect($op;$args): ["eval",call($op;$args)];
def clear($name): effect("RECREATE:sail_int";[ref($name)]);
def unit: v("UNIT");
def gate($exit): [
  decl("u";"unit"), int("length"), put("length";call("zCurrentVL_read";[unit])),
  int("zVL"), put("zVL";v("length")),decl("cond";"bool"),decl("feature";"bool"),
  put("feature";call("zHaveSME";[unit])),put("cond";call("not";[v("feature")])),
  decl("dummy";"unit"),["test",v("cond"),21],decl("ex";"struct:zexception"),
  effect("CREATE:zexception";[ref("ex")]),effect("zError_Undefined";[ref("ex"),unit]),
  effect("COPY:zexception";[v("current_exception"),v("ex")]),put("have_exception";v("true")),
  effect("COPY:sail_string";[v("throw_location"),["string","\"src/instrs64_sme.sail:7.8-7.32\""]]),
  effect("KILL:zexception";[ref("ex")]),jump($exit),
  effect("KILL:zexception";[ref("ex")]),jump(22),put("dummy";unit)
];
def unsigned($w;$dst;$arg): [
  int("tmp"+$dst),effect("RECREATE:lbits";[ref("l")]),
  effect("CONVERT_OF:lbits:fbits";[ref("l"),v($arg),call("UINT64_C";[["lit",($w|tostring)]]),v("true")]),
  clear("a"),effect("sail_unsigned";[ref("a"),v("l")]),
  put("tmp"+$dst;call("CONVERT_OF:mach_int:sail_int";[v("a")])),int($dst),put($dst;v("tmp"+$dst))
];
def convert($dst;$v): effect("CONVERT_OF:sail_int:mach_int";[ref($dst),$v]);
def binary($op;$i;$a;$b;$dst):
  "x\($i)" as $x | "y\($i)" as $y | "z\($i)" as $z |
  [clear($x),convert($x;$a),clear($y),convert($y;$b),clear($z),
   effect($op;[ref($z),v($x),v($y)]),put($dst;call("CONVERT_OF:mach_int:sail_int";[v($z)]))];
def computed($n):
  [int("dim\($n)"),int("product\($n)"),int("lhs\($n)")] +
  binary("ediv_int";0;lit($n);v("zesizze");"lhs\($n)") +
  [int("rhs\($n)")] + binary("ediv_int";1;lit($n);v("zesizze");"rhs\($n)") +
  binary("mult_int";2;v("lhs\($n)");v("rhs\($n)");"product\($n)") +
  binary("mult_int";3;v("product\($n)");v("zesizze");"dim\($n)");
def folded($n): $n/32 * ($n/32) * 32;
def model($dynamic):
  (if $dynamic then "esize" else "32" end) as $sz |
  (if $dynamic then 44 else 12 end) as $step |
  (if $dynamic then 34 else 32 end) as $start |
  ($start+5*$step) as $join | ($join+6) as $exit |
  (if $dynamic then ["a","esize"] else ["a"] end) as $tail |
  (if $dynamic then ["za","zesizze"] else ["za"] end) as $args |
  [128,256,512,1024,2048] as $lengths |
  [$lengths[] as $n | [
    (["\($n)","DIV(\($n), \($sz)) * DIV(\($n), \($sz)) * \($sz)"]+$tail),
    (["INT64_C(\($n))",if $dynamic then "dim\($n)" else "INT64_C(\(folded($n)))" end]+$args),
    (["literal",if $dynamic then "dimension_temp" else "dimension_literal" end]+[$args[]|"name"])
  ]] as $calls |
  ((["let 'VL = CurrentVL_read();","if not_bool(HaveSME()) then {","throw(Error_Undefined())","};"] +
    (if $dynamic then ["let 'esize = 32;"] else [] end) +
    ["let 'a = UInt(A);","match VL {"] +
    [$calls[][0] | .[0]+" => {","execute_X(" + join(", ") + ")","},"] +
    ["_ => ()","}"]) | join("\n")) as $body |
  ($lengths | to_entries | map(.key as $j | .value as $n | ($start+$j*$step) as $i |
    [int("vl\($n)"),put("vl\($n)";v("zVL")),decl("t\($n)";"bool"),
     put("t\($n)";["==",v("vl\($n)"),lit($n)]),["test",["not",v("t\($n)")],$i+7],
     jump($i+$step),jump($i+7)] +
    (if $dynamic then computed($n) else [] end) +
    [put("out";call("zexecute_X";[lit($n),if $dynamic then v("dim\($n)") else lit(folded($n)) end,
     ($args[]|v(.))])),["test",v("have_exception"),$i+$step-1],jump($exit),
     jump($i+$step-1),jump($join+2)] ) | add) as $arms |
  [ $body,"execute_X",[["A",[3,3]]],
    ([["VL","int64_t"],["dim","int64_t"]]+[$tail[]|[.,"int64_t"]]),
    {VL:$lengths,esize:[32]},{dim:["VL",if $dynamic then "'esize" else "32" end]},
    $calls,"zdecode_X","zexecute_X",["unit","zdecode_X",[["uint64_t","zA"]]],true,
    [$calls[] | ["out","zexecute_X",.[1]]],
    ({l:"lbits",a:"sail_int"} + ([range(4) as $n | ("x","y","z") | {key:(.+($n|tostring)),value:"sail_int"}]|from_entries)),7,
    [$lengths[] | [["integer_literal",.],["other"],["unsigned",3,3]]+
      (if $dynamic then [["local_literal",32]] else [] end)],[0,1,2,3,4],
    (gate($exit)+[decl("out";"unit"),decl("copy";"unit")]+
     (if $dynamic then [int("zesizze"),put("zesizze";lit(32))] else [] end)+
     unsigned(3;"za";"zA")+$arms+
     [put("out";unit),jump($join+2),put("copy";v("out")),jump($join+5),
      effect("sail_match_failure";[]),["return",v("copy")],["return",unit]])
  ];
{computed:model(true),folded:model(false)}
