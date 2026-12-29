# Four fetch alternatives with a two-byte T16 read and one optional retry.
def lit($n): ["lit",$n];
def arg($n): ["arg",$n];
def call($name;$args;$yes): ["call",$name,$args,$yes,["raise"]];
def test($c;$a;$b): ["test",$c,$a,$b];
def ret($n): ["ret",lit($n),lit(0)];
def half: ["answer",4,0];
def t16: call("AArch32_MemSingle_read";[arg(0),lit(2)];
    test(["lt",["slice",5,11,half],lit(29)];
        ["ret",lit(2),["cat",lit(0),half]];ret(3)));
def fetch:
    call("Start";[];call("Prepare";[];call("Check";[];
        test(["eq",["reg","nrw"],lit(0)];ret(0);
             test(["eq",["reg","thumb"],lit(1)];call("Align";[];t16);ret(1))))));
def attempt: call("__TryDecodeExecute";[arg(0),arg(1)];ret(0));
def retry: attempt | .[4]=attempt;
def trydecode:
    test(["eq",arg(0),lit(0)];call("ExecuteA64";[arg(1)];ret(0));
    test(["eq",arg(0),lit(1)];call("ExecuteA32";[arg(1)];ret(0));
    test(["eq",arg(0),lit(2)];call("ExecuteT16";[["slice",16,0,arg(1)]];ret(0));
                            call("ExecuteT32";[arg(1)];ret(0)))));
def target: call("__DecodeT16";[["reg","pc"],arg(0)];ret(0));
def path($name;$tree): [$name,$tree,$tree];
[[path("__FetchInstr";fetch),path("__DecodeExecute";retry),
  path("__TryDecodeExecute";trydecode),path("ExecuteT16";target)],
 [[[3,6],[6,9]],[[3,6],[6,9]]]]
