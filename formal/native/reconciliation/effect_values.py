"""Compare normalized execution computations for the remaining 2,509 targets."""
from collections import Counter
import json

import effect_dataflow as data
import effect_graph as graph
import effect_value_rows as rows
import inner_effects
import inner_invocation as iv
import inner_join
import operand_proofs as proof
from open_operands import abi,check,dims

REPORT = "1ac9e413ffc039913458baadd3319d9886c0747b24c121551b65aef4227a65ac"
IMPORTS = "import EffectValueRows\nopen NiuePay.EffectProgram"
FALSE = [
    "indices true 0 2 = [0,1]",
    "indices false 2 0 = [2,1]",
    "indices false (-1) 0 = [-1]",
    "resume ((.raised, 3) : Result Nat) (fun _ => (.normal,4)) = (.normal,4)",
    "resume ((.abort, 3) : Result Nat) (fun _ => (.normal,4)) = (.raised,3)",
    "resume ((.normal, 3) : Result Nat) (fun _ => (.raised,4)) = (.normal,3)",
]


def require(path,test,yes):
    if path is None or (test,yes) in path:
        return path
    if (test,not yes) in path or test==("false" if yes else "true"):
        return None
    if type(test)==tuple:
        if test[0]=="not":
            return require(path,test[1],not yes)
        if test[0]==("andThen" if yes else "orElse"):
            return require(require(path,test[1],yes),test[2],yes)
    return path | {(test,yes)}


class Scope:
    """Check that local reads are dominated by their producers after substitution."""
    def __init__(self,arity):
        self.arity = arity
        self.frames = {}
        self.current = set()
        self.available = {}
        self.counts = Counter()
        self.names = set()

    def read(self,x,path):
        if type(x)!=tuple:
            return
        op = x[0]
        if op in ("ite","andThen","orElse"):
            self.read(x[1],path)
            self.read(x[2],require(path,x[1],op!="orElse"))
            if op=="ite":
                self.read(x[3],require(path,x[1],False))
        elif op=="arg":
            check(0<=x[1]<self.arity,"unknown formal")
        elif op in ("index","carry","exit"):
            fid = x[1]
            check(fid in self.frames and (fid in self.current)==(op!="exit"),"frame phase")
            if op!="index":
                check(0<=x[2]<self.frames[fid][0],"cell index")
            self.ready(self.frames[fid][1:],path,"out of scope cell")
        elif op=="reply":
            self.counts["uses"] += 1
            self.ready(self.available[x[1]],path,"unavailable reply")
        else:
            for operand in x[1:]:
                self.read(operand,path)

    def ready(self,producer,path,msg):
        if path is None:
            return
        pre,active = producer
        check(pre is not None and pre<=path and active<=self.current,msg)

    def block(self,xs,path=frozenset()):
        for e in xs:
            op = e[0]
            self.counts[op] += 1
            if op in ("read","call"):
                if op=="call":
                    self.names.add(e[2])
                    for arg in e[3]:
                        self.read(arg,path)
                check(e[1] not in self.available,"duplicate reply")
                self.available[e[1]] = (path,self.current.copy())
            elif op=="loop":
                _,fid,lo,hi,inc,before,body,after = e
                for a in (lo,hi,*before):
                    self.read(a,path)
                check(fid not in self.frames and inc in (-1,1) and len(before)==len(after),"loop")
                self.frames[fid] = len(before),path,self.current.copy()
                self.current.add(fid)
                self.block(body,path)
                for a in after:
                    self.read(a,path)
                self.current.remove(fid)
            elif op=="branch":
                _,q,l,r = e
                self.read(q,path)
                self.block(l,require(path,q,True))
                self.block(r,require(path,q,False))
            elif op=="write":
                self.names.add("store "+e[1])
                self.read(e[2],path)
            elif op=="throw":
                self.names.add("fault")
                self.read(e[1],path)
            else:
                check(e==("cutoff",),"unsupported command")


def controls(pairs,sigs,names,writes,ss,cs):
    results = []
    for k,c,old,new in [
        ("zexecute_aarch32_instrs_B_Op_A_txt", True, "0xFFFFFFFF", "0xFFFFFFFFFFFFFFFF"),
        ("zexecute_ABS_Z_P_Z__", False, "Z_set(d, VL)", "Z_set(n, VL)"),
        ("zexecute_ABS_Z_P_Z__", False, "elements - 1", "elements - 2"),
        ("zexecute_ABS_Z_P_Z__", False, "Abs(element)", "negate(element)"),
        ("zexecute_PNEXT_P_P_P__", False, "next = next + 1", "next = next + 2"),
        ("zexecute_PNEXT_P_P_P__", False, "next < elements", "next <= elements"),
        ("zexecute_ZERO_ZA_I__", False, "mask[i]", "mask[0]"),
        ("zexecute_ZERO_ZA_I__", False, "0 to 7", "0 to 6"),
        ("zexecute_FCMEQ_P_P_ZZ__", True, "zCmp_EQ !=", "zCmp_LT !="),
    ]:
        raw = (cs if c else ss)[k]
        check(old in raw and old!=new,"test fixture drift "+old)
        tree = graph.syntax.body(raw.replace(old,new,1),c)
        machine = (data.C if c else data.Sail)(sigs[k],names,writes)
        try:
            machine.block(tree)
            ok = data.normalize(machine.out)==pairs[k][int(c)]
        except ValueError:
            ok = False
        check(not ok,"undetected "+old)
        results.append((k,old,new))
    for kind,malformed in [
        ("forward",(("write","dst",("reply",0)),("read",0,"src"))),
        ("untaken",(("branch",("arg",0),(("read",0,"src"),),()),
                    ("write","dst",("reply",0)))),
        ("index",(("write","dst",("index",0)),)),
        ("stale",(("loop",0,0,1,1,(),(("read",0,"src"),),()),
                  ("write","dst",("reply",0)))),
    ]:
        try:
            Scope(1).block(malformed)
        except (ValueError,KeyError):
            results.append((kind,malformed))
        else:
            raise ValueError("accepted "+kind)
    return results


def main():
    a = iv.options(__doc__,["packet","arm","inner","graph"])
    sigs,sites,texts,bodies = graph.inputs(a)
    _,g = dims.pinned(a.graph,graph.REPORT)
    _,old = dims.pinned(a.inner/"effects",inner_effects.REPORT)
    prior = set(json.loads(old["targets.json"]))
    graphs,index = (json.loads(g[f+".json"]) for f in ("graphs","targets"))
    check(set(index)==set(sigs) and prior<=sigs.keys() and len(prior)==64,"prior coverage")
    sail,c,names,writes,_ = graph.parse(sigs,texts,bodies)
    pairs = {}
    stats = Counter()
    casts = Counter()
    widths = {}
    family = Counter()
    for k in sorted(sigs.keys()-prior):
        sig = sigs[k]
        left = data.Sail(sig,names,writes)
        left.block(sail[k])
        right = data.C(sig,names,writes)
        right.block(c[k])
        x,y = data.normalize(left.out),data.normalize(right.out)
        check(x==y,"different value or action in "+k)
        scope = Scope(len(sig["parameters"]))
        scope.block(x)
        projected = {row[0] for row in graphs[index[k]][0]}-{"?","return"}
        check(scope.names==projected,"action set "+k)
        stats.update(scope.counts)
        family[sig["file"]] += 1
        casts.update(map(repr,right.casts))
        if right.wraps:
            widths[k] = right.wraps
        pairs[k] = x,y
    matched = [i for i,(_,_,k) in enumerate(sites) if k in pairs]
    check((len(pairs),len(matched))==(2509,11059),"different coverage")
    negative = controls(pairs,sigs,names,writes,texts,bodies)
    source,symbols,actions,n,terms = rows.generate(pairs)
    files = dict(EffectProgram=(proof.HERE/"EffectProgram.lean").read_text(),EffectValueRows=source)
    report = dict(model=abi.dec.MODEL,signatures=abi.REPORT,join=inner_join.REPORT,
                  graph=graph.REPORT,prior=inner_effects.REPORT,calls=len(matched),programs=n,
                  terms=terms,counts=stats,targets=len(pairs),sources=family,casts=sum(casts.values()),
                  masked=len(widths),changes=len(negative))
    tables = dict(targets={k:x for k,(x,_) in pairs.items()},indices=matched,symbols=symbols,
                  actions=actions,widths=widths,casts=casts,controls=negative)
    print(report,flush=True)
    proof.seal(a,REPORT,files,tables,report,IMPORTS,FALSE)


if __name__=="__main__":
    main()
