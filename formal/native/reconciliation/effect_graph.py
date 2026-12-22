"""Project the execution effects of every target reached from the inner decoders."""
from collections import Counter
import json
import re

import effect_flow as flow
import effect_syntax as syntax
import inner_invocation as iv
import inner_join as join
import operand_proofs as proof
from open_operands import abi, check, dims, read

REPORT = "40cd78e10f0ab03c3768a409df5501ba06f633701a408e3940c8f0fba0800316"
IMPORTS = "import EffectRows\nopen NiuePay.EffectGraph"
FALSE = [
    "lower (.fork 0 1) = .branch 0 1",
    "generated (.invoke 4 0 true) (.result 0 true false) = some (.live 4)",
    "generated (.invoke 4 0 false) (.result 0 true false) = some (.stopped true)",
    "source (.call 1 true 3) (.result 2 false false) = some (.live 3)",
    "source (.call 0 false 3) (.result 0 false true) = some (.live 3)",
    "inside 1 (.fork 0 1) = true",
    "p0.c = []",
]


def inputs(a):
    _, doc = dims.pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    sigs = json.loads(doc["signatures.json"])
    prior, labels = dims.pinned(a.inner/"join",join.REPORT)
    check(prior["signatures"]==abi.REPORT,"unrelated sites")
    sites = json.loads(labels["labels.json"])
    check(len(sites)==11235 and len(sigs)==2573 and
          {k for _,_,k in sites}==sigs.keys(),"coverage")
    tree = a.packet/"inputs/new/arm-v9.4-a"
    pins = abi.source.pin.arm(tree,"new")[0]["inputs"]
    files = {k:read(tree/k,12<<20,p).decode() for k,p in pins}
    decls,_ = abi.source_syntax(files)
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    return sigs, sites, {k:decls[k].body for k in sigs}, {k:model[spans[k]].decode() for k in sigs}


def walk(e):
    if not isinstance(e,tuple) or not e:
        return
    for x in e:
        yield from walk(x)
    if isinstance(e[0],str):
        yield e


def parse(sigs, texts, bodies):
    s, c = {}, {}
    sn, cn, writes = Counter(), Counter(), set()
    for k,sig in sigs.items():
        s[k],c[k] = syntax.body(texts[k],False), syntax.body(bodies[k],True)
        sn.update(e[1] for e in walk(s[k]) if e[0]=="call")
        ins = list(walk(c[k]))
        cn.update(e[1] for e in ins if e[0]=="call")
        local = {x[1] for x in ins if x[0]=="declare"} | {v[1] for v in sig["parameters"]}
        writes.update(x[1] for x in ins if x[0] in ("ref","assign") and
                      x[1].split(".")[0] not in local and not re.fullmatch("zghz3[0-9]+",x[1])
                      and x[1]!="have_exception")
    names = {flow.encode(x) for x in sn if flow.encode(x) in cn and x not in flow.UNOBSERVED}
    omitted = dict(sail={k:n for k,n in sn.items() if flow.encode(k) not in names
                         and k not in ("assert","throw","return")},
                   c={k:n for k,n in cn.items() if k not in names and k!="sail_assert"})
    check(len(names)==459 and len(writes)==48,"unexpected operation vocabulary")
    return s,c,names | {"assert"},writes,omitted


def evidence(sigs,s,c,names,writes):
    src, dst, reductions, partial = {}, {}, [], {}
    for k,sig in sigs.items():
        a = flow.Source(names,writes)
        a.finite = sig["finite"]
        src[k] = flow.events(a.run(s[k]))
        if a.folds:
            used = {x[1] for q,_ in a.folds for x in walk(q) if x[0]=="var"}
            check(used <= a.finite.keys(),"guard without parameter bounds")
            for x in walk(s[k]):
                if x[0] in ("assign","each","let") and x[1] in used:
                    check(x==("assign",x[1],("var",x[1]),True),"mutable parameter")
                if x[0]=="tuple" and isinstance(x[1],tuple):
                    check(not used.intersection(x[1]),"tuple shadow")
            reductions.append((k,{x:a.finite[x] for x in used},a.folds))
        dst[k] = flow.events(flow.Target(names,writes).run(c[k]))
        for (op,pending),_ in dst[k][1].values():
            check(partial.setdefault(op,pending)==pending,"inconsistent exception tests")
    checked = {op for op,pending in partial.items() if pending}
    graphs = {}
    index = {}
    for k in sorted(sigs):
        sail = flow.normalize(src[k],checked)
        emitted = flow.normalize(dst[k],None)
        check(sail==emitted,"execution projection mismatch "+k)
        index[k] = graphs.setdefault((sail,emitted),len(graphs))
    return list(graphs),index,reductions,sorted(checked)


def lean(graphs,index,keys):
    def row(node,c):
        k,b,*ns = node
        if k=="return":
            return ".ret false" if c else ".done"
        if k=="fault":
            return ".ret true" if c else ".raise"
        if k=="?":
            y,n = ns
            return f".branch {n} {y}" if c else f".fork {y} {n}"
        name,test = keys[k],str(b).lower()
        n, = ns
        return f".invoke {n} {name} {test}" if c else f".call {name} {test} {n}"

    def body(nodes,c):
        return "["+", ".join(row(x,c) for x in nodes)+"]"

    lines = ["""import EffectGraph
namespace NiuePay.EffectGraph
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
def validRow (p : String × Pair) := decide (Valid p.2)
"""]
    for i,(s,c) in enumerate(graphs):
        lines.append(f"def p{i} : Pair := ⟨{body(s,False)},\n  {body(c,True)}⟩")
    entries = [f'("{k}",p{i})' for k,i in index.items()]
    groups = []
    for i in range(0,len(entries),48):
        v = "batch"+str(i)
        groups.append(v)
        lines.append(f'def {v} : List (String × Pair) := ['+",\n  ".join(entries[i:i+48])+"]")
        lines.append(f"theorem {v}_ok : {v}.all validRow = true := by decide +kernel")
    lines.append("def batches := ["+",".join(groups)+"]")
    lines.append("theorem certified : batches.all (·.all validRow) = true := by")
    lines.append("  simp only [batches,List.all_cons,List.all_nil,Bool.and_true,\n    "+
                 ",".join(v+"_ok" for v in groups)+"]")
    lines.append("""theorem all_targets {σ : Type} (k : String) (p : Pair) (mem : (k,p) ∈ batches.flatten)
    (r : Effects σ) (safe : Safe p r) (s : σ) (xs : List Input) (z : PC) (u : σ) :
    Run (step generated p.c) r (.live 0) s xs z u ↔
    Run (step source p.sail) r (.live 0) s xs z u := by
  obtain ⟨batch,member,h⟩ := List.mem_flatten.mp mem
  have sat := List.all_eq_true.mp (List.all_eq_true.mp certified batch member) _ h
  exact traces p (of_decide_eq_true sat) r safe _ _ _ _ _

#print axioms certified
#print axioms all_targets
end NiuePay.EffectGraph
""")
    return "\n".join(lines)


def generate(graphs,index):
    ops = Counter(x[0] for j in index.values() for x in graphs[j][0])
    keys = sorted(set(ops)-{"?","return","fault"})
    rows = lean(graphs,index,{k:i for i,k in enumerate(keys)})
    return keys,ops,dict(EffectGraph=(proof.HERE/"EffectGraph.lean").read_text(), EffectRows=rows)


def main():
    a = iv.options(__doc__,["packet","arm","inner"])
    sigs,sites,texts,bodies = inputs(a)
    s,c,names,writes,omitted = parse(sigs,texts,bodies)
    graphs,index,folds,checked = evidence(sigs,s,c,names,writes)
    keys,ops,files = generate(graphs,index)
    count = sum(len(f) for _,_,f in folds)
    check((len(graphs),sum(ops.values()),count,len(checked))==(933,33743,68,179),"coverage")
    report = dict(model=abi.dec.MODEL,signatures=abi.REPORT,join=join.REPORT,
                  targets=len(index),calls=len(sites),graphs=len(graphs),folds=count,
                  nodes=sum(ops.values()),pending=len(checked),keys=len(keys),
                  branches=ops["?"],actions=sum(ops[k] for k in keys))
    tables = dict(graphs=graphs,targets=index,keys=keys,writes=sorted(writes),
                  omitted=omitted,pending=checked,reductions=folds,counts=ops,
                  sites=[index[k] for _,_,k in sites])
    print(report,flush=True)
    proof.seal(a,REPORT,files,tables,report,IMPORTS,FALSE)


if __name__=="__main__":
    main()
