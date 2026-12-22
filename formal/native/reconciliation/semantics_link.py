"""Link unchecked decoder returns to the complete checked LLVM path programs."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import struct
from tempfile import TemporaryDirectory

import dispatch_audit as audit
import execution_dimensions as dims
import integrated_lookup
import operand_proofs as proof
import semantics_decode as decode
import semantics_flow as flow
import semantics_ir as ir

check,read,digest,serialized = proof.check,proof.read,proof.digest,proof.serialized
HERE = Path(__file__).resolve().parent
REPORT = "4879a16638109bc06fe08a7bba5d5964db3aeb5e1b427750a459484d7257d869"

def proc(v):
    a,b,c,d,e = v
    return "⟨%d,%d,%s,%s,%s⟩"%(a,b,*[str(bool(k)).lower() for k in (c,d,e)])

def operation(v,rows):
    if v<=2:
        return [".work",".raise",".catchFlag"][v]
    if v>=131072:
        return ".reset %d"%(v-131072)
    if v>=65536:
        return ".use %d"%(v-65536)
    check(4<=v<4+len(rows),"bad call index")
    return ".call "+proc(rows[v-4])

def block(raw,rows):
    d,k,m,edges,ops = raw
    if k in (0,1):
        check(not edges,"bad return")
        dest = ".ret" if k==0 else ".trap"
    elif k==2:
        check(len(edges)==2,"bad branch")
        dest = ".test %d %d"%edges
    else:
        check(k==3,"bad jump")
        dest = ".jump ["+",".join(map(str,edges))+"]"
    return "⟨%d,%d,[%s],%s⟩"%(d,m,",".join(operation(i,rows) for i in ops),dest)

def generate(pool,names,rows,funcs):
    ordinals = {k.decode():i for i,k in enumerate(names)}
    start = ["namespace NiuePay.SemanticsLink","open SemanticsFlow",
             "set_option autoImplicit false","set_option maxRecDepth 65536",
             "set_option maxHeartbeats 44000000"]
    end = ["end NiuePay.SemanticsLink",""]
    files = {}
    groups = [[],[]]
    bucket,members = [],[]
    for i,k in enumerate(pool):
        idx = ordinals[k]
        r = proc(rows[idx])
        blocks = funcs[k][2]
        if len(blocks)>500:
            validate = "flatValid (by decide +kernel)"
        else:
            validate = "by decide +kernel"
        bucket += [f"def p{i} : Proc := {r}",f"def b{i} : Array Block := #[",
                   ",\n".join(block(b,rows) for b in blocks)+"]",
                   f'def row{i} : Entry := ⟨"{k}",{idx},p{i},b{i},{validate}⟩']
        members.append(f"row{i}")
        if i in (871,len(pool)-1) or sum(map(len,bucket))>36000 or len(members)>=64:
            group = "batch"+str(len(files))
            bucket += [f"def {group} : List Entry := ["+",".join(members)+"]",
                       "#print axioms "+group]
            files[f"SemanticsLinkRows{len(files)}"] = "\n".join(
                ["import SemanticsLinkCode",*start,*bucket,*end])
            groups[int(i>=872)].append(group)
            bucket,members = [],[]
    imports = [f"import {name}" for name in files]
    files["SemanticsLinkRows"] = "\n".join([*imports,"import ExitIndex",*start,
        "def roots : List Entry := ["+",".join(groups[0])+"].flatten",
        "def helpers : List Entry := ["+",".join(groups[1])+"].flatten",
        "theorem targets : roots.map Entry.name = InnerExitIndex.names := by decide +kernel",
        "def clean (r : Entry) := !r.proc.risk && r.proc.decoder && decide (0 < r.proc.rank)",
        "theorem clear : (roots ++ helpers).all clean = true := by decide +kernel",
        "theorem sizes : roots.length = 872 ∧ helpers.length = 65 := by decide +kernel",
        "#print axioms targets","#print axioms clear","#print axioms sizes",*end])
    return files


IMPORTS = """import SemanticsLink
open NiuePay NiuePay.SemanticsFlow NiuePay.SemanticsLink
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000"""
FALSE = [
    'InnerExitIndex.names[0]? = some row1.name',
    'row0.index = row1.index',
    'row0.proc.risk = true',
    'row871.proc.decoder = false',
    'validate p0 #[⟨0,0,[.raise],.ret⟩] = true',
    'validate p0 #[⟨0,0,[.catchFlag],.ret⟩] = true',
    'validate p0 #[⟨0,0,[.call ⟨1,0,true,false,true⟩],.ret⟩] = true',
    'validate p0 #[⟨0,0,[.use 0],.ret⟩] = true',
    'flat p0 #[⟨0,0,[],.jump [1]⟩] = true',
    'flat p0 #[⟨0,0,[],.jump [1]⟩,⟨0,1,[],.ret⟩] = true',
    'flat p0 #[⟨0,0,[.raise],.ret⟩] = true',
    'flat p0 #[⟨0,0,[],.jump []⟩] = true',
]

def index(table,rows):
    """Check every Proc byte in the symbol order reconstructed from the LLVM module."""
    header = struct.pack("<I",len(rows))+b"".join(struct.pack("<IIBBB",*r) for r in rows)
    check(table.startswith(header),"wrong summary table or order")
    offsets = []
    pos = len(header)
    for row in rows:
        begin = pos
        count, = struct.unpack_from("<I",table,pos)
        pos += 4
        check(bool(count)==bool(row[0]),"rank/body mismatch")
        for _ in range(count):
            _,_,width,edges,ops = struct.unpack_from("<IBIII",table,pos)
            pos += 17+width+4*(edges+ops)
            check(pos<=len(table),"truncated block payload")
        offsets.append((begin,pos))
    check(pos==len(table),"trailing data")
    return offsets

def blocks(table,start,end):
    count, = struct.unpack_from("<I",table,start)
    pos = start+4
    out = []
    for _ in range(count):
        d,k,width,num_edges,num_ops = struct.unpack_from("<IBIII",table,pos)
        pos += 17
        mask = int.from_bytes(table[pos:pos+width],"big")
        pos += width
        edges = struct.unpack_from(f"<{num_edges}I",table,pos)
        pos += 4*num_edges
        ops = struct.unpack_from(f"<{num_ops}I",table,pos)
        pos += 4*num_ops
        out.append((d,k,mask,edges,ops))
    check(pos==end,"wrong body length")
    return out

def project(folder,exits):
    report = json.loads(read(folder/"report.json",1<<20,ir.REPORT))
    table = read(folder/"flow.bin",32<<20,ir.FLOW)
    raw = ir.restore(folder/"armv9.ll.gz")
    check(digest(raw)==ir.MODULES["armv9.ll"],"different LLVM module")
    functions = ir.definitions(raw)
    owned,_ = ir.lifecycle(functions)
    _,names,rows,_,_ = ir.summaries(functions,owned)
    check(digest(b"\n".join(names))==report["symbols"] and report["flow"]==ir.FLOW,
          "different LLVM symbols or control-flow artifact")
    offsets = index(table,rows)
    byname = {n.decode():i for i,n in enumerate(names)}
    roots = [v for line in re.findall(r"^def names\d+ : List String := (.*)$",exits,re.M)
             for v in json.loads(line)]
    check(len(roots)==len(set(roots))==872,"wrong closed names")
    # Resolve all direct calls using their original table indices before lowering
    # them to the Proc summaries used by Prefix and the SemanticsCheck reader.
    pool = roots.copy()
    used = set(pool)
    externals = set()
    funcs,inventory = {},[]
    stats = Counter()
    for name in pool:
        i = byname[name]
        start,end = offsets[i]
        rank,_,risk,cleanup,decoder = rows[i]
        check(rank>0 and not risk and decoder and (name not in roots or not cleanup),
              "unresolved or raising entry "+name)
        code = blocks(table,start,end)
        funcs[name] = (start,end-start,code)
        ops = [v for b in code for v in b[4]]
        stats["blocks"] += len(code)
        stats["ops"] += len(ops)
        stats["resets"] += sum(v>=131072 for v in ops)
        stats["uses"] += sum(65536<=v<131072 for v in ops)
        stats["calls"] += sum(4<=v<65536 for v in ops)
        inventory.append(dict(symbol=name,ordinal=i,proc=rows[i],offset=start,size=end-start,
                              digest=digest(table[start:end]),blocks=len(code),ops=len(ops)))
        for op in ops:
            if 4<=op<65536:
                symbol = names[op-4].decode()
                if rows[op-4][0]==0:
                    externals.add(symbol)
                elif symbol not in used:
                    pool.append(symbol)
                    used.add(symbol)
    check((len(pool),len(externals),stats["blocks"],stats["ops"])==(937,89,13067,41146),
          "wrong projected closure")
    index_data = dict(rows=inventory,external=sorted(externals))
    totals = dict(stats,roots=len(roots),executes=sum(k.startswith("zexecute_") for k in roots),
                  helpers=len(pool)-len(roots),externals=len(externals))
    return generate(pool,names,rows,funcs),index_data,totals


def parents(folder,integrated):
    d,dm = dims.pinned(folder/"decode",decode.REPORT)
    f,fm = dims.pinned(folder/"flow",flow.REPORT)
    check(d["integrated"]==integrated_lookup.REPORT and f["parent"]==ir.REPORT and
          f["table"]==ir.FLOW,"mismatched parents")
    exits = read(integrated/"lookup/ExitIndex.lean",16<<20,d["parents"]["ExitIndex"]).decode()
    files = {k[:-5]:v.decode() for data in (dm,fm) for k,v in data.items()
             if k.endswith(".lean") and k!="SemanticsCheck.lean"}
    logs = d["logs"] | f["logs"]
    check(len(files)==23 and proof.validate(files,logs)==d["audited"]+f["audited"],
          "unexpected parent modules")
    return files,logs,d["parents"],exits

def inputs(folder,integrated):
    parent = parents(folder,integrated)
    files,index_rows,stats = project(folder/"ir",parent[-1])
    for name in ("SemanticsLinkCode","SemanticsLink"):
        files[name] = (HERE/(name+".lean")).read_text()
    check(len(files)==37,"wrong generated closure")
    return parent,files,index_rows,stats

def result(files,index_rows,stats,logs):
    data = {k+".lean":v.encode() for k,v in files.items()}
    data["index.json"] = serialized(index_rows)
    report = dict(decode=decode.REPORT,flow=flow.REPORT,ir=ir.REPORT,table=ir.FLOW,
                  stats=stats,modules=290,negative=FALSE,logs=logs,
                  audited=proof.validate(files,logs),files={k:digest(v) for k,v in data.items()})
    data["report.json"] = serialized(report)
    return data

def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("semantics","integrated","packet","arm","lean-bin"):
        p.add_argument("--"+name,type=Path,required=name in ("semantics","integrated"))
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    p.add_argument("--jobs",type=int,choices=range(1,6),default=3)
    a = p.parse_args()
    check(all(bool(x)==bool(a.out) for x in (a.packet,a.arm,a.lean_bin)),
          "use --packet, --arm and --lean-bin with --out only")
    (parent,logs0,pins,_),files,index_rows,stats = inputs(a.semantics,a.integrated)
    if a.archive:
        logs = json.loads(read(a.archive/"report.json",1<<20,REPORT))["logs"]
    else:
        old,expected,generated,_ = decode.inputs(a.packet,a.arm,a.integrated)
        check(pins=={k:digest(v.encode()) for k,v in old.items()} and
              all(parent.get(k)==v for k,v in generated.items()) and
              len(old|parent|files)==290,"base proofs changed")
        with TemporaryDirectory() as tmp:
            root,lean = Path(tmp).resolve()/"proof",a.lean_bin.resolve()
            all_logs = audit.replay(old|parent|files,root,lean,a.jobs)
            check(all(all_logs[k]==v for k,v in (expected|logs0).items()),"parent replay drift")
            proof.reject(root,lean,IMPORTS,FALSE)
            logs = {k:all_logs[k] for k in files}
    data = result(files,index_rows,stats,logs)
    check(digest(data["report.json"])==REPORT,"different proof report")
    if a.archive:
        check({p.name for p in a.archive.iterdir()}==data.keys(),"different file set")
        for k,v in data.items():
            check(read(a.archive/k,2<<20)==v,"changed "+k)
        print("Authenticated 872 named entries and 65 helpers. No Lean execution.")
    else:
        a.out.mkdir(parents=True,exist_ok=False)
        for k,v in data.items():
            (a.out/k).write_bytes(v)
        print("Replayed 290 modules and 12 controls.")

if __name__=="__main__":
    main()
