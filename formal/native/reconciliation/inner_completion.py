"""Join the proved argument vectors to all ordered decoder return paths."""
import inner_exit_index
import inner_invocation as invocation
import inner_join
import inner_returns
from open_operands import dims,check

REPORT = "59a29e91600b4fb69730babc8470f28c319e92d903097fda1c39362c6f125ab5"
PINS = dict(invocation=invocation.REPORT,join=inner_join.REPORT,returns=inner_returns.REPORT)
IMPORTS = "import InnerCompletion\nopen NiuePay"
FALSE = ["InnerExitIndex.unchecked InnerExitIndex.e20.val = false",
         "InnerExitIndex.unchecked InnerExitIndex.e0.val = true",
         "InnerReturns.linked 627 InnerExitIndex.e20.val = true"]


def sources(a):
    files = {}
    for key,pin in PINS.items():
        _,data = dims.pinned(getattr(a,key),pin)
        for k,v in data.items():
            if k.endswith(".lean"):
                check(files.setdefault(k[:-5],v.decode())==v.decode(),"changed source "+k)
    extra = inner_exit_index.generate(a.returns,a.join)
    for k in ("InnerCleanup","InnerCompletion"):
        extra[k] = (invocation.proof.HERE/(k+".lean")).read_text()
    check(not files.keys() & extra.keys(),"replaced module")
    return files | extra


def main():
    a = invocation.options(__doc__,PINS)
    invocation.replay(a,sources,PINS,REPORT,IMPORTS,FALSE,"Return paths")


if __name__=="__main__":
    main()
