#!/usr/bin/env python3
"""Independently replay local argument provenance at the pinned decoder calls."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import permutations
import json
from pathlib import Path
import re
import os
import subprocess
from tempfile import TemporaryDirectory

import dispatch_audit
import execution_provenance as operand
import execution_values as values
from execution_provenance import abi, check, encode

REPORT = "a68626925467f17a6690cfd30ba433fe432025e59661072c5578b3cc329638e4"
LDRBT = "zdecode_aarch32_instrs_LDRBT_A1enc_A_txt"


def inputs(packet, path):
    """Run the original signature audit, then reread both sets of bindings."""
    data = abi.documents(packet,path)
    digest = sha256(data["report.json"]).hexdigest()
    check(digest == abi.REPORT,"unqualified input signatures")
    entries = json.loads(data["sites.json"])
    signatures = json.loads(data["signatures.json"])
    enums = json.loads(data["report.json"])["enums"]
    dispatch = abi.dec.documents(packet,path)
    check(sha256(dispatch["report.json"]).hexdigest() == abi.dec.REPORT,"dispatch argument audit")
    slices = json.loads(dispatch["bindings.json"])
    root = packet/"inputs/new/arm-v9.4-a"
    hashes = dict(abi.source.pin.arm(root,"new")[0]["inputs"])
    files = {name:abi.source.pin.read(root/name,12 << 20,hashes[name]).decode()
             for name in (*abi.source.INSTRUCTIONS,"src/prelude.sail")}
    check("function __UNKNOWN_integer() : unit -> int = undefined\n" in files["src/prelude.sail"],
          "different integer choice")
    _,bodies = abi.source_syntax(files)
    fields = abi.dec.read_source(files)
    code = abi.source.pin.read(path,512 << 20,abi.dec.MODEL)
    spans = abi.census.index(code)
    for key,row in entries.items():
        target,actuals,sail = bodies[key]
        check(target == row["target"] and actuals == [x for x,_,_ in row["calls"]]+row["pruned"],
              "different source invocation")
        abi_types = [a[3] for a in signatures[target]["parameters"]]
        c = code[spans[key]].decode()
        params,_ = abi.head(c,key)
        shape = fields[key]
        check(abi.dec.shape(shape.args) == shape.pattern,"source entry pattern")
        check(slices[key]["slices"] == list(map(list,shape.slices)),"source slice mismatch")
        locations = {encode(x):pair for x,pair in zip(shape.args,shape.slices,strict=True)}
        if locations:
            check(params == ", ".join("uint64_t "+name for name in locations),"entry widths")
        else:
            check(re.fullmatch(r"unit zgsz3\d+",params),"unit entry")
        yield key,sail,c,locations,row["calls"],abi_types,enums


def raw_site(c, index, ys):
    match = list(abi.CALL.finditer(c))[index]
    check(match[3].split(", ") == ys,"different extracted argument names")
    return match


def alternatives(pair):
    for row in permutations(pair.values()):
        if row != tuple(pair.values()):
            yield dict(zip(pair,row,strict=True))


def groups(xs,ys,kinds,types):
    buckets = defaultdict(dict)
    for x,y,kind,typ in zip(xs,ys,kinds if xs else [],types,strict=True):
        if kind == "anonymous":
            abi.insert(buckets[typ],x,y)
    return {typ:p for typ,p in buckets.items() if len(p) > 1}


def provenance(sail,target,pair,call):
    for x,y in pair.items():
        operand.trace(sail,target,x,y,call)
    return operand.origins(sail,target,pair,call)


def test_orders(sail,target,pair,call,record):
    """Check all alternative bijections within one equal-carrier group."""
    reason = operand.origins(sail,target,pair,call)
    failures = Counter()
    xs,ys,_ = record
    site = raw_site(target.text,call,ys)
    for changed in alternatives(pair):
        params = ", ".join(changed.get(x,y) for x,y in zip(xs,ys,strict=True))
        raw = target.text[:site.start(3)]+params+target.text[site.end(3):]
        actual = list(abi.CALL.finditer(raw))[call]
        incoming = actual[3].split(", ")
        check(actual[2] == site[2] and incoming != ys and len(incoming) == len(xs),
              "failed call substitution")
        extracted = {x:y for x,y in zip(xs,incoming,strict=True) if x in pair}
        check(extracted == changed,"wrong edited call")
        try:
            provenance(sail,target,extracted,call)
        except ValueError as exc:
            failures[str(exc)] += 1
        else:
            raise ValueError("accepted equal-type exchange "+str(changed))
    return reason,failures


def changed_call(c,call,ys,indices):
    match = raw_site(c,call,ys)
    altered = ys.copy()
    i,j = indices
    altered[i],altered[j] = ys[j],ys[i]
    check(altered != ys,"inactive call mutation")
    return c[:match.start(3)]+", ".join(altered)+c[match.end(3):]


def ldrbt(sail,target,inputs,call,record):
    xs,ys,kinds = record
    check((xs[2],xs[6]) == ("m","shift_n") and kinds[2] == kinds[6] == "anonymous",
          "different boundary example")
    pair = {xs[i]:ys[i] for i in (2,6)}
    check(provenance(sail,target,pair,call) == "undefined_identity","LDRBT origin kind")
    swapped = changed_call(target.text,call,ys,(2,6))
    altered = list(abi.CALL.finditer(swapped))[call][3].split(", ")
    new_pair = {xs[i]:altered[i] for i in (2,6)}
    old = {"old":pair,"new":new_pair}
    replacement = operand.Target(swapped,inputs|sail.widths)
    for x,y in new_pair.items():
        operand.trace(sail,replacement,x,y,call)
    try:
        operand.origins(sail,replacement,new_pair,call)
    except ValueError as exc:
        check(str(exc) == "undefined origin order","wrong rejection")
        return dict(**old,rejection=str(exc),same_values=True)
    raise ValueError("accepted actual LDRBT exchange")


def graph(target,visited):
    return {name:[[r.line+1,r.operation,r.operands] for r in target.rows[name]]
            for name in sorted(visited)}


def audit(inputs_iter):
    binder,coverage,top,shared,orders = (Counter() for _ in range(5))
    traces,bindings,examples = {},{},{}
    rows = values.Rows()
    boundary = None
    sites = named = 0
    for key,source,c,locations,calls,types,enums in inputs_iter:
        rows.enums = enums
        fields = {k:w for k,(_,w) in locations.items()}
        sail = operand.Sail(source)
        target = operand.Target(c,fields|sail.widths)
        check(len(target.calls) == len(calls) and len(sail.calls) >= len(calls),"call inventory")
        bindings[key] = {}
        for i,record in enumerate(calls):
            xs,ys,kinds = record
            sites += 1
            check(len(xs) == len(types),"wrong arity")
            rows.register(key,sail,target,locations,i,record,types)
            if not xs:
                check(ys == ["UNIT"],"wrong unit")
                coverage["unit"] += 1
                continue
            for x,y,kind in zip(xs,ys,kinds,strict=True):
                if kind == "anonymous":
                    target.visited.clear()
                    src,dst = operand.trace(sail,target,x,y,i)
                    top[src[0]] += 1
                    coverage["anonymous_tree"] += 1
                    node = dict(source=x,slot=y,call=i,source_tree=src,c_tree=dst,
                                producers=graph(target,target.visited))
                    traces.setdefault(key,[]).append(node)
                    examples.setdefault(src[0],(source,c,fields,x,y,i))
                elif kind in ("name","shadow"):
                    category = operand.named_binding(sail,target,x,y,i,fields)
                    binder[category] += 1
                    named += 1
                    if category == "entry":
                        coverage["entry"] += 1
                        continue
                    if y not in bindings[key]:
                        a,b = operand.named_tree(sail,target,x,y,i)
                        bindings[key][y] = [x,a,b]
                    check(bindings[key][y][0] == x,"inconsistent local name")
                    coverage["named_tree"] += 1
                else:
                    check(kind in ("literal","dimension_temp","dimension_literal"),"unknown slot")
                    coverage[kind] += 1
            same = groups(xs,ys,kinds,types)
            if same:
                shared["calls"] += 1
                for pair in same.values():
                    reason,failures = test_orders(sail,target,pair,i,record)
                    shared[reason] += 1
                    shared["slots"] += len(pair)
                    orders.update(failures)
                    examples.setdefault(reason,(source,c,fields,pair,i))
                if key == LDRBT:
                    boundary = ldrbt(sail,target,fields,i,record)
                    examples["LDRBT"] = (source,c,fields,record,i)
    check(sites == 11235 and named == 61764 and sum(coverage.values()) == 74449
          and coverage["anonymous_tree"] == 2976,"different operand coverage")
    check(shared["calls"] == 242 and shared["slots"] == 574 and sum(orders.values()) == 896
          and shared["alias_identity"] == 10 and shared["undefined_identity"] == 24
          and boundary,"different permutation inventory")
    check(coverage["named_tree"] == 61729 and binder["entry"] == 35 and
          len(bindings) == 3909 and len(traces) == 1189,"local coverage")
    check(rows.total == 11235 and rows.complete == 8139 and len(rows.shapes) == 4651
          and sum(rows.counts.values()) == 74449 and rows.counts["other"] == 6043,
          "different ordered value coverage")
    return (dict(coverage=coverage,bindings=binder,anonymous_roots=top,shared=shared,
                 sites=sites,permutations=orders,ldrbt=boundary,mechanized=rows.summary()),
            traces,bindings,rows,examples)


def controls(rows,examples):
    rejected = {}
    def reject(label,fn,*args):
        try:
            fn(*args)
        except ValueError as exc:
            abi.insert(rejected,label,str(exc))
            return
        raise ValueError("accepted incorrect operand "+label)

    def edit(text,before,after):
        check(before != after and before in text,"inactive mutation "+before)
        return text.replace(before,after,1)

    def exchange(text,one,two):
        return edit(edit(edit(text,one,"__OPERAND_TEST__"),two,one),"__OPERAND_TEST__",two)

    source,c,fields,record,i = examples["LDRBT"]
    xs,ys,_ = record
    pair = {xs[j]:ys[j] for j in (2,6)}
    sail = operand.Sail(source)
    ct = operand.Target(c,fields|sail.widths)
    orig = [ct.rows[y][0].operands for y in pair.values()]
    changed = exchange(source,"m : int = undefined;","shift_n : int = undefined;")
    reject("swapped source declarations",provenance,operand.Sail(changed),ct,pair,i)
    changed = exchange(source,"let m = m;","let shift_n = shift_n;")
    reject("swapped source copies",provenance,operand.Sail(changed),ct,pair,i)
    copies = [f"COPY(sail_int)(&{y}, {z});" for y,z in zip(pair.values(),orig,strict=True)]
    changed = edit(c,copies[0],copies[0].replace(orig[0],orig[1]))
    reject("aliased copies",provenance,sail,operand.Target(changed,fields),pair,i)
    blocks = [f"RECREATE(sail_int)(&{y});\n          "+copy
              for y,copy in zip(pair.values(),copies,strict=True)]
    changed = exchange(c,*blocks)
    reject("swapped C copy order",provenance,sail,operand.Target(changed,fields),pair,i)
    changed = edit(c,"&"+orig[0]+", INT64_C(0)","&"+orig[0]+", INT64_C(1)")
    reject("different undefined initializer",provenance,sail,operand.Target(changed,fields),pair,i)
    changed = edit(c,"RECREATE(sail_int)(&"+orig[0]+");","")
    reject("uninitialized scratch",provenance,sail,operand.Target(changed,fields),pair,i)

    # This intentionally succeeds. The guard is outside the assignment projection.
    changed = edit(c,"zConditionPassed(UNIT)","zInITBlock(UNIT)")
    check(provenance(sail,operand.Target(changed,fields),pair,i) == "undefined_identity",
          "guard boundary changed")

    for op in ("signed","unsigned","joined_signed","joined_unsigned"):
        s,t,loc,site,x,y,kind,typ = rows.examples[op]
        _,sign,name,width,point = values.integer_path(t,y,typ,site)
        target = t.lines[point]
        changed = edit(t.text,target,edit(target,f"UINT64_C({width})",f"UINT64_C({width+1})"))
        reject("wrong width "+op,values.atom,s,operand.Target(changed,t.widths),loc,site,x,y,kind,typ)
        other = "signed" if sign == "unsigned" else "unsigned"
        marker = f"sail_{sign}(&"
        read = next(line for line in t.lines if marker in line and
                    line.endswith(", "+re.search(r"\(&(\w+),",target)[1]+");"))
        changed = edit(t.text,read,read.replace(marker,f"sail_{other}(&"))
        reject("wrong sign "+op,values.atom,s,operand.Target(changed,t.widths),loc,site,x,y,kind,typ)
        if op in ("unsigned","signed"):
            changed = edit(t.text,target,target.replace(", "+name+",",", zother,"))
            reject("different input "+op,values.atom,s,operand.Target(changed,t.widths),loc,
                   site,x,y,kind,typ)

    s,t,loc,site,x,y,kind,typ = rows.examples["shift"]
    source = t.rows[y][0].operands
    before = t.rows[source][0].operands
    changed = edit(t.text,before,before.replace("shl_mach_int","shr_mach_int"))
    reject("wrong scaling",values.atom,s,operand.Target(changed,t.widths),loc,site,x,y,kind,typ)

    for op in ("eq","ne","boolVal","local_literal"):
        s,t,loc,site,x,y,kind,typ = rows.examples[op]
        stmt = t.rows[y][0]
        line = t.lines[stmt.line]
        changed = edit(t.text,line,line.replace(stmt.operands,"zother"))
        reject("changed "+op,values.atom,s,operand.Target(changed,t.widths),loc,site,x,y,kind,typ)

    s,t,loc,site,x,y,kind,typ = rows.examples["branch"]
    tmp = t.rows[y][0].operands
    line = t.lines[t.rows[tmp][0].line]
    left,right = re.findall(r"INT64_C\(\d+\)",line)
    changed = edit(t.text,line,exchange(line,left,right))
    reject("reversed alternatives",values.atom,s,operand.Target(changed,t.widths),loc,
           site,x,y,kind,typ)
    guard = re.search(r"if \((z\w+)\)",line)[1]
    cond = t.lines[t.rows[guard][0].line]
    changed = edit(t.text,cond,cond.replace(" == "," != ") if " == " in cond
                   else cond.replace(" != "," == "))
    reject("reversed guard",values.atom,s,operand.Target(changed,t.widths),loc,
           site,x,y,kind,typ)

    s,t,loc,site,x,y,kind,typ = rows.examples["enumVal"]
    ln = t.lines[t.rows[y][0].line]
    changed = edit(t.text,ln,ln.replace(t.rows[y][0].operands,"zNoSuchEnum"))
    reject("different enum initializer",values.atom,s,operand.Target(changed,t.widths),loc,
           site,x,y,kind,typ,rows.enums)
    s,t,loc,site,x,y,kind,typ = rows.examples["increment"]
    changed = t.text.replace("add_int(","sub_int(")
    reject("different increment",values.atom,s,operand.Target(changed,t.widths),loc,
           site,x,y,kind,typ)

    for root,op,new in (("sub","sub_int","add_int"),("mod","emod_int","ediv_int"),
                        ("repeat","replicate_bits","append"),("asl","zasl_Int","sail_signed")):
        s,t,loc,x,y,site = examples[root]
        src = operand.Sail(s)
        changed = t.replace(op+"(",new+"(")
        check(changed != t,"missing arithmetic mutation")
        reject("different "+root,operand.trace,src,operand.Target(changed,loc|src.widths),x,y,site)
    return rejected


FALSE = {
    "sign": "signRead 8 255 = 255",
    "width": "pack 4 31 = 31",
    "overflow": "getSigned (2^63) = some (2^63)",
    "slice": "(slice ⟨5,5,by decide,by decide⟩ 32).toNat = 0",
    "shift": "scaleAmount ⟨0,2,by decide,by decide⟩ 2 8 = some 16",
    "join": "(Pieces.join (.literal 1 1 (by decide)) (.literal 2 0 (by decide))).run 0 = some 1",
    "coverage": "noOther [.other] = true",
    "order": ("cCall 0 (fun _ => ()) 0 [.constant 1 (by decide),.constant 2 (by decide)] = "
              "some [.number 2,.number 1]"),
}


def false_claims(root,lean):
    env = dict(os.environ,LEAN_PATH=str(root),LEAN_NUM_THREADS="1")
    for title,claim in FALSE.items():
        module = ("import ExecutionOperands\nopen NiuePay.ExecutionOperands\n"
                  "example : "+claim+" := by decide\n")
        if title == "order":
            module = module.replace(" := by decide"," := by rfl")
        (root/"False.lean").write_text(module)
        proc = subprocess.run([lean/"lean","-j1","False.lean"],env=env,cwd=root,
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        check(proc.returncode and ("evaluated that the proposition" in proc.stdout
              or "is false" in proc.stdout or "not definitionally equal" in proc.stdout),
              "unexpected Lean control "+title+"\n"+proc.stdout)


def validate(files,logs):
    check(logs.keys() == files.keys(),"proof module inventory")
    for name,raw in files.items():
        namespace = "NiuePay.ExecutionOperands." + ("Fixed." if name == "ExecutionRows" else "")
        claims = re.findall(r"^#print axioms (\w+)$",raw,re.M)
        output = logs[name].strip().splitlines()
        check(len(claims) == len(output) > 0,"Lean report size")
        for claim,line in zip(claims,output,strict=True):
            head = "'"+namespace+claim+"' depends on axioms: "
            check(line.startswith(head) and line[len(head):] in
                  ("[propext, Classical.choice, Quot.sound]","[propext, Quot.sound]","[propext]"),
                  "different dependencies "+line)


def run(packet,model,lean,archive):
    report,traces,bindings,rows,examples = audit(inputs(packet,model))
    report.update(model=abi.dec.MODEL,signatures=abi.REPORT,dispatch=abi.dec.REPORT,
                  controls=controls(rows,examples),false_claims=FALSE,runtime=values.runtime(packet))
    data = {"anonymous.json":abi.serialize(traces),"named.json":abi.serialize(bindings),
            "positions.json":abi.serialize(rows.indices())}
    files = {"ExecutionOperands":(values.HERE/"ExecutionOperands.lean").read_text(),
             "ExecutionRows":values.proof(rows)}
    data.update({name+".lean":body.encode() for name,body in files.items()})
    if archive:
        previous = json.loads(abi.source.pin.read(archive/"report.json",1 << 20,REPORT))
        logs = previous["logs"]
    else:
        check(lean,"supply --lean-bin for fresh proof replay")
        with TemporaryDirectory() as stage:
            root = Path(stage)/"proof"
            logs = dispatch_audit.replay(files,root,lean.resolve(),1)
            false_claims(root,lean.resolve())
    validate(files,logs)
    report.update(logs=logs,files={k:sha256(v).hexdigest() for k,v in data.items()})
    data["report.json"] = abi.serialize(report,pretty=True)
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet",type=Path,required=True)
    parser.add_argument("--model",type=Path,required=True)
    parser.add_argument("--lean-bin",type=Path)
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("--out",type=Path)
    target.add_argument("--archive",type=Path)
    args = parser.parse_args()
    data = run(args.packet,args.model,args.lean_bin,args.archive)
    digest = sha256(data["report.json"]).hexdigest()
    check(digest == REPORT,"changed operand report")
    if args.out:
        args.out.mkdir(parents=True,exist_ok=False)
        for name,body in data.items():
            (args.out/name).write_bytes(body)
    else:
        for name,body in data.items():
            check(abi.source.pin.read(args.archive/name,16 << 20) == body,"changed "+name)
    print("Checked 11,235 calls and all 2,976 anonymous operands."
          " Rejected 896 equal-type permutations.",digest)


if __name__ == "__main__":
    main()
