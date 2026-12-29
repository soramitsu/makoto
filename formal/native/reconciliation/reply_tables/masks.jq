# A small pair of independently lowered programs for exercising the
# mask evaluator. Use an explicit test and jump sequence on the C side.
def variable($s): ["var",$s];
def lit($i): ["lit",($i|tostring)];
def call($f;$args): ["call",$f,$args];
def set($name;$e): ["assign",$name,$e,false];
def number($name): call("UInt";[variable($name)]);
def width($size): call("UINT64_C";[lit($size)]);
def low($key;$size):
    call("CONVERT_OF:lbits:fbits";[variable($key),width($size),variable("true")]);
def transfer:
  [["eval",call("zError_Undefined";[["ref","error"],variable("UNIT")])],
   ["eval",call("COPY:zexception";[variable("current_exception"),variable("error")])],
   set("have_exception";variable("true")),
   ["eval",call("COPY:sail_string";[variable("throw_location"),["string","location"]])],
   ["jump",0]];
def reject_if($c;$cond):
  if $c then [["test",$cond,0]] + transfer
  else [["if",$cond,[["eval",call("raiseUndefined";[])]],[]]] end;
def ones($amount): call("Ones";[["+",lit(1),$amount]]);
def lane($x): call("ZeroExtend";[$x, variable("size")]);
def tile($x): call("Replicate";[$x,call("DIV";[variable("width"),variable("size")])]);
def body($c):
  (if $c then [set("n";low("n";1)),set("s";low("s";6)),set("r";low("r";6))] else [] end) +
  [set("log";call("HighestSetBit";[["@",variable("n"),call("not_vec";[variable("s")])]]))] +
  reject_if($c;["<",variable("log"),lit(1)]) +
  [set("size";["<<",lit(1),variable("log")]),
   ["eval",call("assert";[[">=",variable("width"),variable("size")]])],
   set("mask";call("ZeroExtend";[call("Ones";[variable("log")]),lit(6)])),
   set("s";["&",variable("s"),variable("mask")]),
   set("r";["&",variable("r"),variable("mask")])] +
  reject_if($c;["&",variable("imm"),["==",variable("s"),variable("mask")]]) +
  [set("d";["slice",["-",number("s"),number("r")],["-",variable("log"),lit(1)],lit(0)]),
   set("a";tile(call("ROR";[lane(ones(number("s"))),number("r")]))),
   set("b";tile(lane(ones(number("d"))))),
   ["return",call("pairResult";[variable("a"),variable("b")])]];
def generated:
  body(true) as $ops |
  ($ops | length) as $last |
  [range(0;$last) as $n | $ops[$n] |
   if .[0] == "test" then .[2] = ($n+6)
   elif .[0] == "jump" then .[1] = $last
   else . end] + [["jump",$last+1]];
def program($ops): [["DecodeBitMasks",["n","s","r","imm","width"],$ops,null]];
[program(body(false)),program(generated)]
