#!/usr/bin/env python3
"""Select the actual call ordinal in every decoder with more than one static call."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import dispatch_audit
import operand_proofs as proof
import terminal_boot
import inner_lengths_paths as paths
import execution_dimensions as dims
from execution_dimensions import abi, check, read

HERE = Path(__file__).resolve().parent
REPORT = "698db3ea40e3c5f7032f975ece21859722a5cb9527349e27d78ce7d1de678001"
PARENTS = ("ExecutionOperands","ExecutionWrites","ScalarValues","ScalarWords","ScalarScan")


def helper(text,model,spans):
    name = "CurrentVL_read"
    definition = terminal_boot.sail_function(name,text)
    check(definition=="""function CurrentVL_read () = {
    let 'SVL = CurrentSVL_read();
    return(if HaveSME() & PSTATE.SM == 0b1 then SVL else CurrentNSVL_read())
}""","different length chooser")
    inventory = terminal_boot.flag("features",text.encode())
    names,_,wrappers = json.loads(inventory)
    check(names[233]=="FEAT_SME" and wrappers["HaveSME"]==233,"SME binding")
    low = """function LowestSetBit x = {
    foreach (i from 0 to ('N - 1) by 1 in inc) {
        if [x[i]] == 0b1 then {
            return(i)
        };
        ()
    };
    return('N)
}"""
    check(text.count(low)==1,"source low scan")
    code = {k:model[spans[k]] for k in ("zCurrentVL_read","zHaveSME","zLowestSetBit")}
    # The length definition immediately follows the ordered wrapper templates.
    length,sme = [terminal_boot.flag("template",inventory,str(i).encode()).decode()
                  for i in (len(wrappers),list(wrappers).index("HaveSME"))]
    for k,template in zip(code,(length,sme,proof.scalar_scan(False)),strict=True):
        abi.census.correspond(template.encode(),code[k])
    return {k:sha256(v).hexdigest() for k,v in code.items()}


def labels_for(k,s,c,fields,expected,actuals,order,offset,control):
    """Bind both selector trees to the same sealed ordered call inventory."""
    pruned = expected["pruned"]
    wanted = expected["calls"]
    calls = abi.CALL.findall(c)
    check(actuals==[p[0] for p in wanted]+pruned,"wrong Sail arguments")
    row,trace = paths.read(s,c,fields,pruned)
    check(len(wanted)==len(row["c_calls"])==len(calls),"wrong arm count")
    for i,((_,name,raw),(_,ys,_)) in enumerate(zip(calls,wanted,strict=True)):
        check(name==expected["target"] and raw.split(", ")==ys,"wrong C arguments")
        check(order[offset+i]==[k,i,name] and control[offset+i][0]==row["gated"],
              "wrong ordered site or gate")
    row.update(offset=offset,target=expected["target"],count=len(calls))
    return row,trace


def controls(samples):
    checks = []

    def reject(tag,record,src=None,c=None):
        body,code,fields,pruned = record
        check((src and src!=body) or (c and c!=code),"empty mutation "+tag)
        try:
            paths.read(src or body,c or code,fields,pruned)
        except (ValueError,IndexError,KeyError,StopIteration):
            checks.append(tag)
            return
        raise ValueError("accepted change "+tag)

    length = samples["VL"]
    body,code,_,_ = length
    reject("altered source length",length,src=body.replace("128 =>","129 =>",1))
    reject("wrong C equality",length,c=code.replace("== INT64_C(128)","== INT64_C(129)",1))
    reject("streaming read",length,c=code.replace("zCurrentVL_read(","zCurrentSVL_read("))
    reject("lost pending flag",length,c=code.replace("if (have_exception)","if (zVL)",1))
    reject("wrong pending exit",length,c=re.sub(r"if \(have_exception\) \{  goto \w+;",
           "if (have_exception) {  goto end_block_exception_0;",code,1))
    reject("unmatched miss",length,c=re.sub(r"goto case_\d+;","goto case_0;",code,1))
    reject("lost default",length,src=body.replace("_ => ()","_ => {\nassert(false)\n}"))
    i = code.index("zexecute_")
    reject("success skips wrong group",length,c=code[:i]+re.sub(
           r"goto finish_match_\d+;","goto finish_match_0;",code[i:],1))
    nested = samples["joined"]
    body,code,_,_ = nested
    reject("nested key",nested,src=body.replace("match VL {","match SVL {",1))
    reject("changed size write",nested,src=body.replace("esize = 16","esize = 32",1))
    reject("lost failure",nested,src=body.replace("assert(false)","assert(true)"))
    scoped = samples["gated"]
    reject("condition mismatch",scoped,c=scoped[1].replace("zConditionPassed(UNIT)","true"))
    insert = samples["insert"]
    body,code,_,_ = insert
    reject("lost low-bit guard",insert,src=body.replace("size > 3","size > 4"))
    reject("changed pruning",insert,src=body.replace("256 =>","512 =>"))
    reject("wrong index order",insert,src=body.replace("then 128 else 64","then 64 else 128"))
    return checks


def audit(packet,arm,root,operands):
    parent,bound = dims.pinned(operands/"sites",proof.SITE_REPORT)
    check(parent["model"]==abi.dec.MODEL and parent["signatures"]==abi.REPORT,
          "wrong site parent")
    order,control = [json.loads(bound[key+".json"]) for key in ("labels","sites")]
    offsets = {k:n for n,(k,i,_) in enumerate(order) if i==0}
    check(len(order)==len(control)==11235 and len(offsets)==3909,"site count")
    _,sigs = dims.pinned(arm/"compiler/execution-formals",abi.REPORT)
    expected = json.loads(sigs["sites.json"])
    _,forms = dims.pinned(arm/"compiler/formals",abi.dec.REPORT)
    bindings = json.loads(forms["bindings.json"])
    _,dimension = dims.pinned(root/"execution-dimensions",dims.REPORT)
    existing = json.loads(dimension["dimensions.json"])
    tree = packet/"inputs/new/arm-v9.4-a"
    files = {k:read(tree/k,12<<20,h).decode() for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    _,bodies = abi.source_syntax(files)
    fields = abi.dec.read_source({k:files[k] for k in abi.source.INSTRUCTIONS})
    model = read(arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    helpers = helper("\n".join(files.values()),model,spans)
    records,traces,samples = {},{},{}
    rows,positions,assertions,unreachable = [],[],[],[]
    for k,site in sorted(expected.items()):
        if len(site["calls"])<=1:
            continue
        target,actuals,body = bodies[k]
        code = model[spans[k]].decode()
        shape = fields[k]
        check(target==site["target"] and abi.dec.shape(shape.args)==shape.pattern and
              bindings[k]["slices"]==list(map(list,shape.slices)),"field projection")
        field_map = dict(zip(map(abi.encode,shape.args),bindings[k]["slices"],strict=True))
        params,_ = abi.head(code,k)
        check(params==", ".join("uint64_t "+y for y in field_map) if field_map
              else re.fullmatch(r"unit zgsz3\d+",params),"reordered fields")
        row,tr = labels_for(k,body,code,field_map,site,actuals,order,offsets[k],control)
        records[k],traces[k] = row,tr
        s_lines = body.strip().splitlines()
        c_lines = paths.paths.prepare(code).splitlines()
        src_assert = [i for i,l in enumerate(s_lines) if "assert(" in l]
        c_assert = [i for i,l in enumerate(c_lines) if "sail_assert(" in l]
        for (i,sl,text),(j,cl) in zip(row["source_assertions"],row["c_assertions"],strict=True):
            check(i==j and sl in src_assert and cl in c_assert and
                  s_lines[sl].strip().removesuffix(";")==text,"source assertion index")
            assertions.append([k,src_assert.index(sl),i,c_assert.index(cl)])
        emitted_false = [i for i,n in enumerate(c_assert) if "sail_assert(false," in c_lines[n]]
        check(len(emitted_false)==sum(kind=="assert" for _,_,kind,*_ in row["fallbacks"]),
              "other constant assertions")
        unreachable.extend((k,i) for i in emitted_false)
        sample = body,code,field_map,site["pruned"]
        samples.setdefault(row["mode"],sample)
        if row["gated"]:
            samples.setdefault("gated",sample)
        for i,(x,y) in enumerate(zip(row["source_calls"][:row["count"]],row["c_calls"],strict=True)):
            positions.append([k,i])
            rows.append([k,i,row["offset"]+i,x,y,[g[:2] for g in row["guards"][i] if g[2]]])
    check(len(records)==1769 and len(positions)==9095 and set(existing)<=records.keys() and
          sum(len(v["calls"]) for v in expected.values() if len(v["calls"])==1)==2140,
          "multiple call inventory")
    check(len(assertions)==75 and len(unreachable)==58,"selector assertions")
    checks = controls(samples)
    tagged = [[r["mode"],paths.shape(r["source"]),paths.shape(r["emitted"]),traces[k],
               len(r["c_calls"]),r["offset"]] for k,r in sorted(records.items())]
    ids,source = proof.write_checker("selectors",tagged).split(b"\n",1)
    for i,(k,idx) in enumerate(zip(sorted(records),json.loads(ids),strict=True)):
        records[k].update(program=idx,inventory_index=i)
    table = source.decode()
    lean = {k:bound[k+".lean"].decode() for k in PARENTS}
    lean["InnerLengths"] = (HERE/"InnerLengths.lean").read_text()
    lean["InnerLengthRows"] = table
    stats = dict(model=abi.dec.MODEL,signatures=abi.REPORT,formals=abi.dec.REPORT,
                 dimensions=dims.REPORT,sites=proof.SITE_REPORT,decoders=len(records),
                 calls=len(positions),sizes=Counter(len(r["c_calls"]) for r in records.values()),
                 modes=Counter(r["mode"] for r in records.values()),helpers=helpers,controls=checks,
                 fallback=Counter(ty for r in records.values() for k,i,ty,*_ in r["fallbacks"]),
                 programs=len({r["program"] for r in records.values()}),prior_dimensions=len(existing))
    for key in ("source_assertions","transfers","skipped","source_calls","c_calls"):
        stats[key] = sum(len(r[key]) for r in records.values())
    return stats,dict(paths=records,positions=positions,arms=rows,assertions=assertions,
                      unreachable=unreachable),lean


def result(stats,products,files,logs):
    data = {k+".json":abi.serialize(body) for k,body in products.items()}
    data.update({k+".lean":v.encode() for k,v in files.items()})
    stats.update(logs=logs,audited=dispatch_audit.verified(files,logs),
                 files={k:sha256(v).hexdigest() for k,v in data.items()})
    data["report.json"] = abi.serialize(stats,pretty=True)
    return data


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ("packet","arm","root","operands"):
        cli.add_argument("--"+key,type=Path,required=True)
    cli.add_argument("--lean-bin",type=Path)
    dest = cli.add_mutually_exclusive_group(required=True)
    dest.add_argument("--out",type=Path)
    dest.add_argument("--archive",type=Path)
    args = cli.parse_args()
    stats,products,files = audit(args.packet,args.arm,args.root,args.operands)
    if args.archive:
        logs = json.loads(read(args.archive/"report.json",1<<20,REPORT))["logs"]
    else:
        check(args.lean_bin,"supply --lean-bin for fresh proof replay")
        with TemporaryDirectory() as stage:
            logs = dispatch_audit.replay(files,Path(stage)/"proof",args.lean_bin.resolve(),1)
    data = result(stats,products,files,logs)
    digest = sha256(data["report.json"]).hexdigest()
    check(digest==REPORT,"changed selector proof "+digest)
    if args.out:
        args.out.mkdir(parents=True,exist_ok=False)
        for name,raw in data.items():
            (args.out/name).write_bytes(raw)
    else:
        for name,raw in data.items():
            check(read(args.archive/name,16<<20)==raw,"changed "+name)
    print("Verified selectors for 9,095 static calls in 1,769 decoders.",digest)


if __name__=="__main__":
    main()
