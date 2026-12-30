"""Link unchecked decoder returns to the complete checked LLVM path programs."""
import argparse
import json
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import dispatch_audit as audit
import integrated_policy
import operand_proofs as proof
import semantics_ir as ir
import terminal_boot

check,read,digest,serialized = proof.check,proof.read,proof.digest,proof.serialized
HERE = Path(__file__).resolve().parent
REPORT = "4879a16638109bc06fe08a7bba5d5964db3aeb5e1b427750a459484d7257d869"

COVER = HERE/"decoder_cover"
DECODE_REPORT = "eb8a3f07e1e32502d317c45af0c3967af8415f882f1f3c281e08974ad8e953ec"

def decode_inputs(packet, arm, integrated):
    files,old,doc = terminal_boot.call_inputs(packet,arm)
    folder = arm/"compiler/terminal"
    report = json.loads(read(folder/"report.json",1<<20,terminal_boot.CALLS))
    terminal_boot.native("call-claims",report["results"])
    check(dict(**doc,results=report["results"]) == report and
          read(folder/"TerminalProgram.lean",1<<20) == files["TerminalProgram"].encode(),
          "different terminal packet")
    old.update(report["results"])
    record,inner = proof.pinned(integrated/"lookup",proof.STAGES["policy"]["report"])
    shared = {k[:-5]:v.decode() for k,v in inner.items() if k.endswith(".lean")}
    check(len(shared)==92 and files.keys().isdisjoint(shared),"different inner modules")
    check(proof.validate(shared,record["logs"])==record["audited"],"inner logs")
    files.update(shared)
    old.update(record["logs"])
    check(len(files)==230 and files.keys()==old.keys(),"different base proof closure")
    model,_,_,rules = integrated_policy.inputs(packet,arm)
    src = audit.read_source(packet/"inputs/new/arm-v9.4-a")
    gen = audit.read_generated(model)
    stats = audit.paired("compare",src,gen)
    fresh = audit.paired("modules",src,gen)
    fresh["DispatchClassification"] = audit.classification(src[0])
    for k in ("SailFields","Dispatch","DispatchExceptions"):
        fresh[k] = (HERE/(k+".lean")).read_text()
    check(len(fresh)==70 and all(files[k]==v for k,v in fresh.items()),"changed dispatch model")
    sources = ("InnerJoinRows","TerminalProgram","InnerGuardedRows","InnerReplyRows","InnerBuiltinRows")
    templates = (COVER/("SemanticsDecode"+name+".lean.in") for name in ("Names","Chunk","Tables"))
    new = json.loads(audit.invoke("decoder_cover",[],src[0],*(files[k].encode() for k in sources),
                                  *(read(path,65536) for path in templates)))
    for suffix in ("Index","Route","Body","Step","All"):
        name = "SemanticsDecode"+suffix
        new[name] = (HERE/(name+".lean")).read_text()
    check(len(new)==19,"wrong composed proof count")
    summary = dict(terminal=terminal_boot.CALLS,integrated=proof.STAGES["policy"]["report"],
        policy_model=integrated_policy.MODEL,policy_replies=rules,groups=stats["groups"],
        clauses=3939,terminals=30,inner=3909,it_preconditions=24,calls=11235,targets=2573,
        raw_dispatch_modules=len(fresh),parents={k:digest(v.encode()) for k,v in files.items()})
    return files,old,new,summary

def run_decode(a):
    check(bool(a.lean_bin)==bool(a.out),"use --lean-bin with --out")
    files,logs,new,summary = decode_inputs(a.packet,a.arm,a.integrated)
    plan = json.loads(read(COVER/"claims.json",1<<20))
    proof.seal(a,DECODE_REPORT,new,{},summary,plan["imports"],plan["controls"],
               jobs=a.jobs,parents=(files,logs))


PATHS = HERE/"flow_paths"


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
    return json.loads(audit.invoke("flow_paths",[],table,b"\n".join(names),rows,exits.encode(),
        read(PATHS/"Batch.lean.in",65536),read(PATHS/"SemanticsLinkRows.lean.in",65536)))


def parents(folder,integrated):
    d,dm = proof.pinned(folder/"decode",DECODE_REPORT)
    f,fm = proof.pinned(folder/"flow",ir.FLOW_REPORT)
    check(d["integrated"]==proof.STAGES["policy"]["report"] and f["parent"]==ir.REPORT and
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

REACHED_REPORT = "d5274ced48c5b8d48ee993d53de96ea3eedca73849db95003d6858895c828716"
NAME = "SemanticsReached"


def run_flow(a):
    table = a.ir/"flow.bin"
    expected = ir.record("flow",read(a.ir/"report.json",1<<20,ir.REPORT)).decode()
    read(table,32<<20,ir.FLOW)
    config = json.loads(ir.record("plan",args=(ir.PLAN,)))["flow"]
    files = {k:read(HERE/(k+".lean"),1<<20).decode() for k in config["modules"]}
    driver = read(HERE/"SemanticsCheck.lean",1<<20)
    if a.out:
        check(a.lean_bin,"missing --lean-bin")
        lean = a.lean_bin.resolve()/"lean"
        with TemporaryDirectory() as tmp:
            env = dict(os.environ,LEAN_PATH=tmp,LEAN_NUM_THREADS="1")
            def run(*args):
                return subprocess.check_output([lean,"-j1","-DwarningAsError=true",*args],
                                               cwd=tmp,env=env,text=True)
            for k in config["modules"][:2]:
                (Path(tmp)/(k+".lean")).write_text(files[k])
                run("-o",k+".olean",k+".lean")
            (Path(tmp)/"SemanticsCheck.lean").write_bytes(driver)
            check(run("--run","SemanticsCheck.lean",table.resolve())==expected,"different flow check")
    print("Flow accepted",expected.strip(),flush=True)
    proof.seal(a,ir.FLOW_REPORT,files,{},dict(parent=ir.REPORT,table=ir.FLOW,output=expected),
               config["imports"],config["controls"],{"SemanticsCheck.lean":driver})


def run_pending(a):
    read(a.pending/"report.json",1<<20,ir.FLOW_REPORT)
    raw = ir.restore(a.ir/"armv9.ll.gz")
    check(digest(raw)==ir.MODULES["armv9.ll"],"other model")
    stats,writes = json.loads(proof.run_checker("reconciliation/pending_writes",["inventory"],[raw]))
    mutations = json.loads(proof.run_checker("reconciliation/pending_writes",["controls"],[]))
    plan = json.loads(read(HERE/"pending_writes/claims.json",1<<20))
    files = {"SemanticsPending":read(HERE/"SemanticsPending.lean",1<<20).decode()}
    print(stats["counts"],flush=True)
    report = dict(parent=ir.FLOW_REPORT,ir=ir.REPORT,stats=stats,mutations=mutations)
    proof.seal(a,ir.PENDING_REPORT,files,dict(writes=writes),report,
               plan["imports"],plan["controls"])


def component_logs(root):
    return {k:json.loads(read(root/k/"report.json",limit,h))["logs"]
            for k,h,limit in (("link",REPORT,2<<20),("pending",ir.PENDING_REPORT,1<<20))}


def closure(a,components=None):
    (base,previous,pins,_),added,_,_ = inputs(a.semantics,a.integrated)
    old,expected,generated,_ = decode_inputs(a.packet,a.arm,a.integrated)
    ir.record("parents",old,pins,base,generated)
    files = old|base|added|{k:read(HERE/(k+".lean"),1<<20).decode()
                           for k in ("SemanticsPending","SemanticsABI")}
    return files,dict(components or {},expected=expected,previous=previous)


def compare_reached(root,packet,arm,prior,logs):
    components = component_logs(root)
    components["abi"] = json.loads(read(root/"abi/report.json",2<<20,ir.ABI_REPORT))["logs"]
    modules,expected,generated,_ = decode_inputs(packet,arm,prior)
    base,previous,pins,_ = parents(root,prior)
    ir.record("parents",modules,pins,base,generated)
    source = read(HERE/(NAME+".lean"),1<<20)
    audited = proof.validate({NAME:source.decode()},{NAME:logs[NAME]})
    data = dict(components,expected=expected,previous=previous,identity=ir.ABI_REPORT,audited=audited)
    return ir.record("reached",logs,data,source,args=(ir.PLAN,))


def reject_reached(work,lean,plan):
    source = read(HERE/(NAME+".lean"),1<<20)
    for i,(name,_,_) in enumerate(plan["mutations"]):
        header,body = ir.record("edit",source,args=(ir.PLAN,str(i))).split(b"\n",1)
        (work/"Changed.lean").write_bytes(body)
        failed = subprocess.run([lean/"lean","-j1","-s131072","Changed.lean"],cwd=work,
            env=dict(os.environ,LEAN_PATH=str(work),LEAN_NUM_THREADS="1"),
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        check(failed.returncode==1,"unexpected Lean exit for "+name)
        ir.record("reject",failed.stdout.encode(),args=header.decode().split())
        print("Rejected altered premise or behavior in",name,flush=True)


def run_reached(a):
    check(bool(a.lean_bin)==bool(a.out),"use --lean-bin with --out")
    args = a.semantics,a.packet,a.arm,a.integrated
    if a.archive:
        raw = read(a.archive/"report.json",4<<20,REACHED_REPORT)
        check(compare_reached(*args,json.loads(raw)["logs"])==raw,"changed joint proof report")
        print("Matched 293 cold replay records, including 12 reached-call claims.",flush=True)
        return
    lean = a.lean_bin.resolve()
    plan = json.loads(ir.record("plan",args=(ir.PLAN,)))
    modules,_ = closure(a)
    modules[NAME] = read(HERE/(NAME+".lean"),1<<20).decode()
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()/"proof"
        raw = compare_reached(*args,audit.replay(modules,work,lean,a.jobs))
        check(digest(raw)==REACHED_REPORT,"changed proof transcript")
        proof.reject(work,lean,plan["abi"]["imports"],plan["abi"]["controls"])
        reject_reached(work,lean,plan)
    a.out.mkdir(parents=True,exist_ok=False)
    (a.out/"report.json").write_bytes(raw)
    print("Checked all 293 modules and rejected seven false claims and five changed proofs.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    stage = p.add_mutually_exclusive_group()
    stage.add_argument("--flow",action="store_true")
    stage.add_argument("--pending",type=Path,metavar="FLOW")
    stage.add_argument("--decode",action="store_true")
    stage.add_argument("--reached",action="store_true")
    for name in ("semantics","integrated","packet","arm","lean-bin","ir"):
        p.add_argument("--"+name,type=Path)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    p.add_argument("--jobs",type=int,choices=range(1,6),default=3)
    a = p.parse_args()
    if a.decode:
        if not (a.packet and a.arm and a.integrated) or a.ir or a.semantics:
            p.error("--decode takes --packet, --arm and --integrated")
        return run_decode(a)
    if a.pending:
        if not a.ir or any((a.packet,a.arm,a.semantics,a.integrated)):
            p.error("--pending FLOW takes --ir and an optional --lean-bin")
        return run_pending(a)
    if a.flow:
        if not a.ir or any((a.packet,a.arm,a.semantics,a.integrated)):
            p.error("--flow takes --ir and an optional --lean-bin")
        return run_flow(a)
    if not (a.semantics and a.integrated) or a.ir:
        p.error("expected --semantics and --integrated")
    if a.reached:
        if not (a.packet and a.arm):
            p.error("--reached requires --packet and --arm")
        return run_reached(a)
    check(all(bool(x)==bool(a.out) for x in (a.packet,a.arm,a.lean_bin)),
          "use --packet, --arm and --lean-bin with --out only")
    (parent,logs0,pins,_),files,index_rows,stats = inputs(a.semantics,a.integrated)
    replay = None
    if a.out:
        old,expected,generated,_ = decode_inputs(a.packet,a.arm,a.integrated)
        check(pins=={k:digest(v.encode()) for k,v in old.items()} and
              all(parent.get(k)==v for k,v in generated.items()) and
              len(old|parent|files)==290,"base proofs changed")
        replay = old|parent,expected|logs0
    plan = json.loads(read(PATHS/"claims.json",1<<20))
    report = dict(decode=DECODE_REPORT,flow=ir.FLOW_REPORT,ir=ir.REPORT,table=ir.FLOW,
                  stats=stats,modules=290)
    proof.seal(a,REPORT,files,dict(index=index_rows),report,plan["imports"],plan["controls"],
               jobs=a.jobs,parents=replay)


if __name__=="__main__":
    main()
