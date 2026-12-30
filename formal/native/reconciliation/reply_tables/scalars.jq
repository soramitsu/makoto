# Small independent trees that exercise all scalar cases without a Sail checkout.
def v($n): ["var",$n];
def lit($n): ["lit",($n|tostring)];
def call($f;$args): ["call",$f,$args];
def ret($x): ["return",$x];
def set($var;$x): ["assign",$var,$x,false];
def cut($x;$n): ["slice",$x,["-",$n,lit(1)],lit(0)];
def sat($name;$signed;$wide):
  (if $signed then call("pow2";[["-",v("N"),lit(1)]]) else call("pow2";[v("N")]) end) as $size |
  ["-",$size,lit(1)] as $hi |
  (if $signed then call("negate";[$size]) else lit(0) end) as $lo |
  [$name, (["i","N"] + (if $wide then ["M"] else [] end)),
   ([["if",[">",v("i"),$hi],[set("r";$hi),set("q";v("true"))],
     [["if",["<",v("i"),$lo],[set("r";$lo),set("q";v("true"))],
       [set("r";v("i")),set("q";v("false"))]]]]]
    + (if $wide then
        [set("out";call("Zeros";[v("M")])),
         ["if",[">",v("N"),lit(0)],
          [set("out";call("replaceField";[v("out"),["-",v("N"),lit(1)],lit(0),cut(v("r");v("N"))]))],[]]]
       else [set("out";cut(v("r");v("N")))] end)
    + [ret(["pair",v("out"),v("q")])]),null];
def discard($k):
  [$k,["i","N"],[["tuple",["x","q"],call($k+"Q";[v("i"),v("N")]),[ret(v("x"))]]],null];
def xregs($c):
  (if $c then "zget_R" else "_R" end) as $get |
  (if $c then "zset_R" else "emit" end) as $put |
  (if $c then v("UNIT") else lit(0) end) as $done |
  ["X_read",["i","w"],[["if",["!=",v("i"),lit(31)],
    [ret(cut(call($get;[v("i")]);v("w")))],
    [ret(call("Zeros";[v("w")]))]]],null],
  ["X_set",["i","w","x"],[["if",["!=",v("i"),lit(31)],
    [["eval",call($put;[v("i"),call("ZeroExtend";[v("x"),lit(64)])])]],[]],
    ret($done)],null];
def a32:
  ["R_read",["i"],[ret(cut(call("_R";[call("LookUpRIndex";[v("i")])]);lit(32)))],null],
  ["R_set",["i","x"],[ret(call("emitBits";[v("i"),lit(31),lit(0),v("x")]))],null];
def compiled:
  ["R_read",["i"],[ret(["&",call("safe_rshift";[v("UINT64_MAX"),lit(32)]),
                         [">>",call("zget_R";[v("i")]),lit(0)]])],null],
  ["R_set",["i","x"],[ret(call("zset_R_bits";[v("i"),
      call("CONVERT_OF:sbits:fbits";[v("x"),call("UINT64_C";[lit(32)]),v("true")])]))],null],
  ["get_R",["i"],[["match",v("i"),[range(31)|[tostring,[ret(v("zR"+tostring))]]]]],null],
  (["set_R","set_R_bits"][] as $f |
   [$f,["i","x"],[["match",v("i"),[range(31)|
     ("zR"+tostring) as $r | [tostring,
      [set($r;if $f=="set_R" then v("x")
              else call("vector_update_subrange_lbits";[v($r),lit(31),lit(0),v("x")]) end),
       ret(v("UNIT"))]]]]],null]);
{
  helpers:[false,[xregs(false),sat("SignedSatQ";true;false),discard("SignedSat"),
                  sat("UnsignedSatQ";false;false),discard("UnsignedSat"),sat("ZeroUnsignedSatQ";false;true)]],
  sail:[false,[a32,xregs(false),
       ["LookUpRIndex",["i"],[["match",v("i"),[["13",[ret(lit(13))]],["_",[ret(v("i"))]]]]],null]]],
  c:[true,[compiled,xregs(true)]]
}
