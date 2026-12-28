"""Regenerate all execution rows against the actual translated bodies in both builds."""
import argparse
import json
from pathlib import Path

import effect_graph as graph
import inner_effects as count
import integrated_build as build
import integrated_policy as policy
from open_operands import abi, check, dims, read
from operand_proofs import JOIN_REPORT, digest, serialized

REPORT = "61f3927dbf9a2d17caf7ef0df65e390cd7f748b5f8d2a7908a0a52aefcf4f066"


def compare(a):
    _,data = dims.pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    sigs = json.loads(data["signatures.json"])
    _,labels = dims.pinned(a.inner/"join",JOIN_REPORT)
    headers = json.loads(labels["headers.json"])
    calls = json.loads(labels["labels.json"])
    names = [k for k,*_ in headers]
    check(len(set(names))==len(names)==3909 and len(sigs)==2573 and
          len(calls)==11235 and {k for _,_,k in calls}==sigs.keys(),"population")
    tree = a.packet/"inputs/new/arm-v9.4-a"
    files = {k:read(tree/k,12<<20,h).decode() for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    decls,_ = abi.source_syntax(files)
    text = {k:decls[k].body for k in sigs}
    original = build.original(a.arm)
    model,_,_ = build.inputs(a.packet,a.arm)
    revised,_ = policy.apply(model,policy.select(policy.source(a.packet)[0]))
    check(digest(revised)==policy.MODEL,"different candidate")
    keys = sorted(set(names)|sigs.keys())
    def project(model):
        spans = abi.census.index(model)
        return {k:model[spans[k]] for k in keys}
    blocks = project(revised)
    check(blocks==project(original)==project(model),"different decoder or execution text")
    hashes = {k:digest(b) for k,b in blocks.items()}
    del original,model,revised
    print("Identical C definitions",len(hashes),flush=True)
    bodies = {k:blocks[k].decode() for k in sigs}
    left,right,ops,writes,omitted = graph.parse(sigs,text,bodies)
    rows,index,folds,checked = graph.evidence(sigs,left,right,ops,writes)
    _,g = dims.pinned(a.effects/"graph",graph.REPORT)
    for key,v in dict(graphs=rows,targets=index,reductions=folds,pending=checked,omitted=omitted,
                      writes=sorted(writes),sites=[index[k] for _,_,k in calls]).items():
        check(serialized(v)==g[key+".json"],"graph table "+key)
    _,old = dims.pinned(a.inner/"effects",count.REPORT)
    prior = sorted(k for k in sigs if "DecodePredCount(" in text[k])
    earlier = [count.target(k,decls[k],bodies[k],sigs[k]) for k in prior]
    check(len(prior)==64 and serialized(earlier)==old["rows.json"],"different count rows")
    _,v = dims.pinned(a.effects/"values",graph.VALUE_REPORT)
    keys = sorted(sigs.keys()-set(prior))
    pairs,_,_,_,_,matched = graph.compare_values(sigs,keys,ops,writes,left,right,rows,index,calls)
    module,symbols,actions,n,terms = graph.programs(pairs)
    check(module.encode()==v["EffectValueRows.lean"] and n==1500 and len(matched)==11059,
          "different value proof")
    for key,table in dict(symbols=symbols,actions=actions,indices=matched,
                          targets={k:x for k,(x,_) in pairs.items()}).items():
        check(serialized(table)==v[key+".json"],"different "+key)
    manifest = dict(build=build.REPORT,policy=policy.REPORT,signatures=abi.REPORT,
                    labels=JOIN_REPORT,graph=graph.REPORT,values=graph.VALUE_REPORT,
                    counts=count.REPORT,decoders=len(names),targets=len(sigs),sites=len(calls),
                    graphs=len(rows),terms=terms,programs=n,symbols=len(symbols),actions=len(actions),
                    earlier=len(prior),valuePairs=len(pairs),definitions=digest(serialized(hashes)))
    return {"report.json":serialized(manifest),"definitions.json":serialized(hashes)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("packet","arm","inner","effects"):
        p.add_argument("--"+name,type=Path,required=True)
    m = p.add_mutually_exclusive_group(required=True)
    m.add_argument("--out",type=Path)
    m.add_argument("--archive",type=Path)
    a = p.parse_args()
    items = compare(a)
    pin = digest(items["report.json"])
    print("Matched execution projections",pin)
    check(pin==REPORT,"different projections")
    if a.out:
        a.out.mkdir()
        for k,v in items.items():
            (a.out/k).write_bytes(v)
    else:
        check({p.name for p in a.archive.iterdir()}==items.keys(),"wrong projection inventory")
        for k,v in items.items():
            check(read(a.archive/k,2<<20)==v,"changed "+k)


if __name__=="__main__":
    main()
