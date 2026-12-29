#!/usr/bin/env python3
"""Compare lexical paths and executed stores of multiply assigned Arm operands."""
import argparse
from collections import Counter,defaultdict
from hashlib import sha256
from itertools import islice
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import dispatch_audit
import operand_proofs as proof
import execution_writes_values as values
import open_operands as inventory
import scalar_inputs

abi,dims,check,read = inventory.abi,inventory.dims,inventory.check,inventory.read
HERE = Path(__file__).resolve().parent
REPORT = "e6f53d71a6b59b977ebcc0ce66e045a1eb2d37ee3394778168b1f7553683dbf1"


def feature(text):
    check(re.findall(r"^function HaveFP16Ext\(\) = .+$",text,re.M)==
          ["function HaveFP16Ext() = true"],"different FP16 feature")


def runtime(packet):
    lib = inventory.base.values
    with TemporaryDirectory() as tmp:
        stage = Path(tmp)/"lib"
        lib.release.stage_library(packet/"inputs/releases/sail-0.19.tbz",stage)
        source = read(stage/"sail.c",2<<20,lib.C_HASH).decode()
    check("void UNDEFINED(lbits)(lbits *rop, const sail_int len)\n{\n  zeros(rop, len);\n}"
          in source,"undefined bitvector initializer")
    return lib.C_HASH


def defaults(model,spans,names,enums):
    result = {}
    for name in sorted(names):
        k = name.removeprefix("zundefined_").replace("zz","z")
        tag = abi.encode(enums[k][0])
        code = model[spans[name]].decode()
        dest,value = re.findall(r"(zcbz3\d+) = (z\w+);",code)[0]
        check(value==tag and re.findall(r"return (\w+);",code)[0]==dest and
              code.count(dest+" = ")==1,"different enum initializer")
        result[k] = tag
    return result


def kind(ctx,x,ty,i):
    if ty is None:
        if x=="Rmhi":
            return ("bits",values.integer(1))
        if x=="wback":
            return ("boolean",)
        if x=="memop":
            return ("enum","MemOp")
        check(x in ("datasize","esize","scale","inc_name","container_size","size","destsize"),
              "unexpected additional local")
        return ("integer",)
    source,c = ty[2:]
    if c in ("sail_int","int64_t"):
        return ("integer",)
    if c=="bool":
        return ("boolean",)
    if c.startswith("enum ") and c=="enum "+abi.encode(source):
        return ("enum",source)
    m = re.fullmatch(r"bits\((\d+|'(?:esize|datasize))\)",source)
    check(m and c in ("uint64_t","sbits"),"unexpected type "+source)
    if m[1].isdigit():
        return ("bits",values.integer(int(m[1])))
    key = abi.encode(m[1][1:])
    return ("bits",ctx.local(key,ctx.sail.paths["#calls"][i][1],ctx.c.calls[i]))


def controls(sample):
    """Reject changed tests, assignments and transfers after bypassing file hashes."""
    src,code,fields,x,y,i,tags = sample
    tests = []
    def reject(name,fn):
        try:
            fn()
        except ValueError:
            tests.append(name)
            return
        raise ValueError("accepted control "+name)
    def mutate(name,s,c):
        check((s,c)!=(src,code),"control did not mutate")
        reject(name,lambda:values.Context(s,c,fields,tags).project(x,y,i))
    left,right = "ReduceOp_FMINNUM","ReduceOp_FMAXNUM"
    mutate("source test",src.replace("if o1 == 0b1","if o1 == 0b0"),code)
    mutate("emitted test",src,code.replace("zo1 == UINT64_C(0b1)","zo1 == UINT64_C(0b0)"))
    mutate("source alternatives",src.replace(left,"OLD").replace(right,left).replace("OLD",right),code)
    mutate("emitted assignment",src,code.replace("z"+left,"z"+right))
    mutate("match exit",src,re.sub(r"goto finish_match_\d+;","goto end_block_exception_0;",code,1))
    mutate("unmatched transfer",src,code.replace("if (have_exception)", "if (have_exception) goto other;"))
    reject("FP16 disabled",lambda:feature("function HaveFP16Ext() = false\n"))
    reject("incomplete match",lambda:values.paths.compact(["0b00","0b01","0b11"]))
    no = values.integer(0)
    reject("uninitialized",lambda:proof.projected([(((no,no),(no,no),(no,no)),("integer",))]))
    return tests


def consumers(ctx,scalar):
    """Locate each use in the assignment that consumes it, before any later writes."""
    out = defaultdict(list)
    sail = ctx.sail
    def visit(x,limit,chain,i,j):
        op,*args = x
        if op=="id":
            name, = args
            if abi.encode(name) in ctx.fields or name in scalar_inputs.CONSTANTS:
                return
            check(name not in chain,"cyclic scalar use")
            body = sail.expression(name)
            if body[0]=="writes":
                out[name].append((i,j,limit,chain))
                alts = body[1:]
            else:
                alts = [body]
            for a,(_,n,_) in zip(alts,sail.paths[name],strict=True):
                visit(a,n,chain+(name,),i,j)
        else:
            for child in args:
                if isinstance(child,(list,tuple)):
                    visit(child,limit,chain,i,j)
    for i,j,x,a in scalar:
        visit(a,sail.paths[x][-1][1],(x,),i,j)
    return out


def checked_length(events,reads,cl,n):
    check(reads and all(sum(sl<line for _,sl,*_ in events)==n for _,_,line,_ in reads),
          "stale source selector")
    check(sum(m<cl for _,sl,m,*_ in events)==n,"stale C selector")
    check(0<n<=len(events),"empty prefix")


def cutoff(ctx,x,y,events,reads):
    """Use the earliest consuming C instruction, ignoring allocation and store sites."""
    written = {m for _,_,m,*_ in events}
    use = re.compile(r"\b"+y+r"\b")
    sites = [(n,l) for n,l in enumerate(ctx.c.lines)
             if n not in written and use.search(l) and not l.startswith("RECREATE(")
             and not (l.endswith(" "+y+";") and " = " not in l)]
    if x=="scale":
        # Four copies feed switch comparisons. The fifth is the scalar value.
        check(len(sites)==5,"scale copy count")
        for n,l in sites[:-1]:
            dst, = re.findall(r"COPY\(sail_int\)\(&(z\w+), "+y+r"\);",l)
            check(any("= eq_int("+dst+", " in z for z in ctx.c.lines[n+1:n+8]),
                  "unexpected scale use")
        sites = sites[-1:]
    cl,line = sites[0]
    n = len(events)
    if x=="wback":
        check(n==2 and line=="if (zwback) {" and
              all(chain==("tagchecked",) for _,_,_,chain in reads) and
              cl<ctx.c.rows["ztagchecked"][0].line<=ctx.c.rows["ztagchecked"][-1].line<
              events[-1][2],"wrong pre-write use")
        try:
            checked_length(events,reads,cl,n)
        except ValueError as error:
            check(str(error)=="stale source selector","wrong stale mutation")
        else:
            raise ValueError("accepted stale final wback")
        n = 1
    checked_length(events,reads,cl,n)
    return cl,n


def batches(histories):
    while batch := list(islice(histories,128)):
        yield batch


def audit(packet,arm,root):
    request,scalar = defaultdict(list),defaultdict(list)
    for k,i,j,x,y,label,a,b in inventory.read_open(arm,root):
        if a[0] in inventory.SCALAR:
            scalar[k].append((i,j,x,a))
        if a[0]=="writes":
            request[k].append((i,j,x,y,a,b))
    for k,x,y in scalar_inputs.guarded(packet,arm,root):
        request[k].append((0,-1,x,y,None,None))

    parent,docs = dims.pinned(arm/"compiler/execution-formals",abi.REPORT)
    sites,signatures = [json.loads(docs[f+".json"]) for f in ("sites","signatures")]
    _,forms = dims.pinned(arm/"compiler/formals",abi.dec.REPORT)
    slices = json.loads(forms["bindings.json"])
    tree = packet/"inputs/new/arm-v9.4-a"
    files = {k:read(tree/k,12<<20,h).decode()
             for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    feature(files["src/impdefs.sail"])
    _,bodies = abi.source_syntax(files)
    dec = abi.dec.read_source({k:files[k] for k in abi.source.INSTRUCTIONS})
    model = read(arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    enums = parent["enums"].copy()
    raw = re.search(r"enum Constraint = \{[^}]+\}",files["src/v8_base.sail"])
    names = enums["Constraint"] = re.findall(r"Constraint_\w+",raw[0])
    decl = "enum zConstraint { "+", ".join(map(abi.encode,names))+" };"
    check(decl.encode() in model,"constraint tags")
    tags = {abi.encode(tag):(ty,n) for ty,names in enums.items() for n,tag in enumerate(names)}
    check(len(tags)==sum(map(len,enums.values())),"ambiguous tags")
    bindings,locals_,programs,erasures = [],[],{},Counter()
    types,starts,replies = Counter(),Counter(),Counter()
    initial = set()
    prefixes = []
    sample = None
    # Keep the source and C contexts for a bounded batch. The checker
    # returns one normalized trace and its required replies per history.
    def histories():
        for k,refs in sorted(request.items()):
            target,actuals,body = bodies[k]
            expected = sites[k]
            check(target==expected["target"] and actuals==
                  [xs for xs,_,_ in expected["calls"]]+expected["pruned"],"changed call")
            code = model[spans[k]].decode()
            emitted = abi.CALL.findall(code)
            shape = dec[k]
            check(abi.dec.shape(shape.args)==shape.pattern and
                  slices[k]["slices"]==list(map(list,shape.slices)),"decoder fields")
            fields = dict(zip(map(abi.encode,shape.args),shape.slices,strict=True))
            params,_ = abi.head(code,k)
            check(params==", ".join("uint64_t "+y for y in fields),"field order")
            ctx = values.Context(body,code,fields,tags)
            local_names = {x for i,j,x,*_ in refs if j<0}
            uses = consumers(ctx,scalar[k]) if local_names else {}
            check(set(uses)==local_names,"selector domain")
            parameters = signatures[target]["parameters"]
            for i,j,x,y,a,b in sorted(refs):
                if j>=0:
                    check(emitted[i][2].split(", ")[j]==y and actuals[i][j]==x,"wrong slot")
                    pair = (ctx.sail.expression(x),ctx.c.writers(x,y,i)[0])
                    check(json.loads(json.dumps(pair))==[a,b],"different history")
                    ty = parameters[j]
                else:
                    ty = None
                vals = ctx.project(x,y,i)
                if j<0:
                    cl,count = cutoff(ctx,x,y,ctx.entries(x,y,i),uses[x])
                    prefixes.append([k,x,y,count,len(vals),cl,uses[x]])
                    vals = vals[:count]
                yield k,i,j,x,y,ctx,vals,kind(ctx,x,ty,i),(body,code,fields,x,y,i,tags)

    for batch in batches(histories()):
        traces = proof.projected([(vals,ty) for *_,vals,ty,sample_info in batch])
        for (k,i,j,x,y,ctx,vals,ty,sample_info),(trace,needs) in zip(batch,traces,strict=True):
            gated,carrier,start,_ = trace
            if gated:
                sg = ctx.sail.paths["#calls"][i][0][0]
                cg = ctx.c.paths[ctx.c.calls[i]][0]
                check(sg[0]=="ConditionPassed()" and sg[2] and cg[2] and
                      ctx.c.pred(*cg[:2])==("condition",),"ungated call")
            idx = programs.setdefault(trace,len(programs))
            if gated:
                needs.append("ConditionPassed")
            starts[start[0]] += 1
            marks = []
            for path,n,m,v,_,erased in ctx.entries(x,y,i)[:len(vals)]:
                marks.append([n,m,[(s,c,truth) for q,truth,s,c in path],erased])
                erasures.update(erased)
                if v[0]=="undefined_enum":
                    initial.add(v[1])
            if j>=0:
                types[carrier[0]] += 1
                replies.update(needs)
                bindings.append([k,i,j,x,y,idx,needs,marks])
            else:
                locals_.append([k,x,y,idx,len(vals),needs])
            if k=="zdecode_fminnmp_advsimd_pair_aarch64_instrs_vector_reduce_fp_maxnm_sisd" and x=="op":
                sample = sample_info
    positions = [r[:3] for r in bindings]
    check(len(set(map(tuple,positions)))==len(positions)==2810 and
          len(set(tuple(r[:3]) for r in locals_))==len(locals_)==576,"coverage")
    stale = sum(n<m for k,x,y,n,m,*_ in prefixes)
    check(stale==68,"pre-write reads")
    report = dict(stale_controls=stale,local_uses=sum(len(r[-1]) for r in prefixes),model=abi.dec.MODEL,dispatch=abi.dec.REPORT,signatures=abi.REPORT,
                  operands=inventory.base.REPORT,dimensions=dims.REPORT,
                  runtime=runtime(packet),enum_defaults=defaults(model,spans,initial,enums),
                  calls=len({(k,i) for k,i,_ in positions}),decoders=len({r[0] for r in positions}),
                  all_decoders=len(request),positions=len(positions),locals=len(locals_),
                  programs=len(programs),alternatives=sum(len(r[-1]) for r in bindings),
                  kinds=types,starts=starts,helpers=replies,controls=controls(sample),
                  with_replies=sum(bool(r[-2]) for r in bindings),
                  helper_values=sum(any(n!="ConditionPassed" for n in r[-2]) for r in bindings),
                  elisions=sorted(erasures.items()))
    products = dict(prefixes=prefixes,bindings=bindings,positions=positions,locals=sorted(locals_),traces=list(programs))
    _,table = proof.expressions("writes",[list(programs),sorted(erasures)])
    return report,products,table


def run(packet,arm,root,lean,archive):
    report,products,table = audit(packet,arm,root)
    _,parent = dims.pinned(root/"execution-operands",inventory.base.REPORT)
    data = {k+".json":abi.serialize(body) for k,body in products.items()}
    files = dict(ExecutionOperands=parent["ExecutionOperands.lean"].decode(),
                 ExecutionWrites=(HERE/"ExecutionWrites.lean").read_text(),
                 ExecutionWritesRows=table)
    data.update({k+".lean":body.encode() for k,body in files.items()})
    if archive:
        previous = json.loads(read(archive/"report.json",1<<20,REPORT))
        logs = previous["logs"]
    else:
        check(lean,"supply --lean-bin for fresh proof replay")
        with TemporaryDirectory() as stage:
            logs = dispatch_audit.replay(files,Path(stage)/"proof",lean.resolve(),1)
    report.update(audited=dispatch_audit.verified(files,logs),logs=logs,
                  files={k:sha256(v).hexdigest() for k,v in data.items()})
    data["report.json"] = abi.serialize(report,pretty=True)
    return data


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ("packet","arm","root"):
        cli.add_argument("--"+key,type=Path,required=True)
    cli.add_argument("--lean-bin",type=Path)
    mode = cli.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    args = cli.parse_args()
    data = run(args.packet,args.arm,args.root,args.lean_bin,args.archive)
    digest = sha256(data["report.json"]).hexdigest()
    check(digest==REPORT,"changed write proof "+digest)
    if args.out:
        args.out.mkdir(parents=True,exist_ok=False)
        for name,body in data.items():
            (args.out/name).write_bytes(body)
    else:
        for name,body in data.items():
            check(read(args.archive/name,16<<20)==body,"changed "+name)
    print("Verified 2,810 guarded arguments and 576 local dependencies.",digest)


if __name__=="__main__":
    main()
