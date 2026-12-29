"""Supply decoder-local identity and argument expressions for every early helper."""
from collections import Counter
import json
from pathlib import Path
import re

import inner_observe
import inner_paths
from inner_paths import ep,stream,pred,exits,proof,dims,check

REPORT = "af3217391df9b90079615cb18788017550274cd998f6cafc1f524f86fcaa31d7"


def match(ctx,kind,v,y,n,m):
    if kind=="CheckMOPSEnabled":
        check(v==kind+"()" and "z"+kind+"(UNIT);" in y,"unexpected MOPS parameters")
        return [],[],[]
    xs = v.split(kind+"(")[1].rsplit(")",1)[0].split(", ")
    ys = y.split("z"+kind+"(")[1][:-2].split(", ")
    if kind=="DecodeBitMasks":
        check(re.fullmatch(r"&z\w+",ys.pop(0)),"tuple result argument")
    terms = []
    for x,z in zip(xs,ys,strict=True):
        if x=="UInt(0x18)":
            check(kind=="AArch64_SystemAccessTrap","other system syndrome")
            t = ("lit",str(int(x[5:-1],16)))
        else:
            t = ep.parse_sail(x)
        ep.match(ctx.sail,t,ctx.c.pred(z,m),())
        terms.append(ctx.value(stream.paths.source_expr(t),n,m))
    return xs,ys,terms


def collect(rs,tags,events):
    result = []
    needed = []
    for k,(src,code,fields) in rs.items():
        expected = [(a[1],a[2],n,m) for n,m,_,a in events[k][2] if a[0]=="helper"]
        needed.extend((k,kind,i) for kind,i,_,_ in expected)
        if not expected:
            continue
        s = ep.Sail(stream.adapt_source(src))
        s.paths = stream.paths.source_paths(s.text)
        q = pred.Flow(stream.adapt_c(k,code),{k:v[1] for k,v in fields.items()}|s.widths)
        pred.configure(s,q)
        pairs = inner_paths.align_events(k,s,q)
        ctx = pred.Context(s,q,fields,tags)
        for kind,i,n,m in expected:
            ((ty,v),_,a),((z,y),_,b) = pairs[i]
            check(ty==kind==z and (a,b)==(n,m),"other call identity")
            xs,ys,terms = match(ctx,kind,v,y,n,m)
            if kind=="DecodeBitMasks":
                check(len(xs)==5,"mask parameters")
            result.append([k,kind,i,xs,ys,terms])
    check([tuple(x[:3]) for x in result]==needed and len(set(needed))==88 and
          sum(len(x[-1]) for x in result)==196,"uncovered requests")
    return result


def module(result):
    refs,defs = proof.expressions("terms",[a for *_,terms in result for a in terms])
    lines = ["import InnerRequests","namespace NiuePay.InnerRequests",
                     "open InnerObserve InnerPaths ExecutionWrites","set_option autoImplicit false",
                     "set_option maxRecDepth 8192","set_option maxHeartbeats 10000000"]
    lines.extend(defs.splitlines())
    sites = []
    for k,kind,i,_,_,terms in result:
        args = ",".join(refs[a] for a in terms)
        sites.append(f'⟨"{k}","{kind}",{i},[{args}]⟩')
    lines.append("def sites : List Site := [\n  "+",\n  ".join(sites)+"]")
    lines.append("""
theorem count : sites.length = 88 := by rfl
theorem arguments : (sites.map (fun s => s.arguments.length)).sum = 196 := by rfl
theorem exact_sites :
    sites.map (fun s => find sites s.decoder s.name s.ordinal) = sites.map some := by rfl

theorem matched (s : Site) (mem : s ∈ sites) :
    find sites s.decoder s.name s.ordinal = some s := List.map_inj_left.mp exact_sites s mem

theorem every {σ : Type} (m : Machine σ) (decoder : String)
    (h : Handlers σ) (ok : Agrees h) (es : List Event) (simple : InnerObserve.pure es)
    (start : Store σ) (code : Code)
    (stable : Stable (install (scope m sites decoder h) es) code.early) :
    let a := install (scope m sites decoder h) es
    generated a code.early ⟨start,none⟩ =
      encode (source (snapshot a start) code.early start) :=
  simulation _ _ _ stable (checks _ es simple (handler_eq m sites decoder h ok))

#print axioms count
#print axioms arguments
#print axioms exact_sites
#print axioms matched
#print axioms every
end NiuePay.InnerRequests
""")
    return "\n".join(lines)


IMPORTS = "import RequestRows\nopen NiuePay.InnerRequests"
FALSE = ["sites.length = 12","sites.length = 87"]


def main():
    p = proof.parser(__doc__)
    for name in ("operands","paths","observe","lengths","returns"):
        p.add_argument("--"+name,type=Path,required=True)
    args = p.parse_args()
    _,raw = dims.pinned(args.paths,inner_paths.REPORT)
    _,obs = dims.pinned(args.observe,inner_observe.REPORT)
    rs,tags,_,_ = inner_paths.inputs(args)
    data = collect(rs,tags,json.loads(raw["events.json"]))
    files = {k[:-5]:v.decode() for k,v in obs.items() if k.endswith(".lean")}
    files.update(InnerRequests=(proof.HERE/"InnerRequests.lean").read_text(),RequestRows=module(data))
    report = dict(paths=inner_paths.REPORT,observe=inner_observe.REPORT,
                  counts=Counter(r[1] for r in data),decoders=len({r[0] for r in data}),
                  oracles=proof.contracts([[t for r in data for t in r[-1]]])[0])
    print(report,flush=True)
    proof.seal(args,REPORT,files,dict(requests=data),report,IMPORTS,FALSE)


if __name__=="__main__":
    main()

