# Small independent Sail and C trees. One pattern enables the first lane.
def v($x): ["var",$x];
def lit($x): ["lit",$x|tostring];
def call($k;$args): ["call",$k,$args];
def ret($x): ["return",$x];
def set($k;$x): ["assign",$k,$x,false];
def choose($p;$a;$b): ["if",$p,$a,$b];
def f($k;$args;$code): [$k,$args,$code,null];
def single($k;$args;$value): f($k;$args;[ret($value)]);
def word($x): call("UINT64_C";[lit($x)]);
def unit: ret(v("UNIT"));
def n: v("n");
def width: v("width");
def bank($b): call("vector_access_zz5vecz8z5bvz9";[v($b),n]);
def last: ["-",width,lit(1)];
def lo: ["*",n,width];
def hi: ["-",["+",lo,width],lit(1)];
def upper: call("pow2";[choose(v("u");width;last)]);
def lower: choose(v("u");lit(0);call("neg_int";[call("pow2";[last])]));
def bounded:
    [set("max";["-",upper,lit(1)]),set("min";lower),
     set("above";[">",v("x"),v("max")]),
     set("below";choose(v("above");v("false");["<",v("x"),v("min")])),
     set("result";choose(v("above");v("max");choose(v("below");v("min");v("x"))))];
def sat: ["|",v("above"),v("below")];
def write($k;$b):
    f($k;["n","width","data"];
        [["eval",call("vector_update_zz5vecz8z5bvz9";[["ref",$b],v($b),n,
             call("vector_update_subrange_lbits";[bank($b),last,lit(0),v("data")])])],unit]);
[
  [
    single("DecodePredCount";["pat","esize"];choose(["==",v("pat"),lit("0b00001")];lit(1);lit(0))),
    single("asl_Int";["x","u"];choose(v("u");call("UInt";[v("x")]);call("SInt";[v("x")]))),
    single("Extend";["x","width","u"];choose(v("u");
      call("ZeroExtend";[v("x"),width]);call("SignExtend";[v("x"),width]))),
    f("SatQ";["x","width","u"];bounded+[ret(["pair",["slice",v("result"),last,lit(0)],sat])]),
    single("Elem_read";["data","n","width"];["slice",v("data"),hi,lo]),
    single("PredTest";["mask","x","width"];
      choose(["==",call("FirstActive";[v("mask"),v("x"),width]),lit("0b1")];lit("0b1000");lit("0b0110")))
  ],
  [
    f("DecodePredCount";["pat","esize"];
      [["test",["==",v("pat"),word(1)],2],ret(lit(1)),ret(lit(0))]),
    f("asl_Int";["x","u"];
      [["test",v("u"),2],ret(call("sail_unsigned";[v("x")])),ret(call("sail_signed";[v("x")]))]),
    f("Extend";["x","width","u"];[["test",v("u"),2],ret(call("zero_extend";[v("x"),width])),
      ret(call("sign_extend";[v("x"),width]))]),
    ["SatQ",["x","width","u"],bounded+[
        set("pair.ztup0";call("zinteger_subrange";[v("result"),last,lit(0)])),
        set("pair.ztup1";sat)],"pair"],
    single("Elem_read";["data","n","width"];call("vector_subrange_lbits";[v("data"),hi,lo])),
    single("Elem_set";["data","n","width","new"];
      call("vector_update_subrange_lbits";[v("data"),hi,lo,v("new")])),
    single("PredTest";["mask","x","width"];
      choose(["==",call("bitvector_access";[v("x"),lit(0)]),word(1)];word(8);word(6))),
    f("X_read";["n","width"];[["test",call("zneq_int";[n,lit(31)]),2],
      ret(call("vector_subrange_lbits";[call("zget_R";[n]),last,lit(0)])),ret(call("zZeros";[width]))]),
    f("X_set";["n","width","data"];[["test",call("zneq_int";[n,lit(31)]),2],
      ["eval",call("zset_R";[n,v("data")])],unit]),
    single("Z_read";["n","width"];call("vector_subrange_lbits";[bank("z_Z"),last,lit(0)])),
    write("Z_set";"z_Z"),write("P_set";"z_P")
  ]
]
