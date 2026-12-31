"""Qualify the joint ASR and MOPS semantic projections for the two integrated profiles."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from threading import get_ident
import argparse
import os
import subprocess
import json
import re
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import terminal_boot as shift
import effect_graph as graph
import integrated_build as build
import dispatch_audit as audit
from integrated_build import Policy as policy
import operand_proofs as proof
from operand_proofs import abi, check, read, digest, serialized

REPORT = "81f363d28cc9f2cfd7f16814d0529f034e890d30ae630998b564e2d72523cddc"
FILES = """
EffectA32Words IntegratedShift IntegratedShiftCall IntegratedWires
EffectMopsChoice IntegratedMemory IntegratedMemorySetup IntegratedMemoryResume
IntegratedCursor IntegratedStage IntegratedStart IntegratedStream IntegratedStore
IntegratedAddresses IntegratedFootprint IntegratedOutcome IntegratedRegisters
IntegratedRun IntegratedFinal IntegratedProtocol IntegratedOverlap IntegratedSilent
""".split()
IMPORTS = """import IntegratedSilent
import IntegratedOverlap
import IntegratedBank
open NiuePay.IntegratedMemory NiuePay.IntegratedShift NiuePay.IntegratedShiftCall
open NiuePay.IntegratedCursor NiuePay.IntegratedStage NiuePay.IntegratedStart
open NiuePay.IntegratedRows NiuePay.IntegratedWires NiuePay.IntegratedOverlap"""
FALSE = [
    "shifted 32 2147483648 33 = 0",
    "shifted 8 127 7 = 255",
    "shifted 8 128 1 = 64",
    "mask 8 = 256",
    "wrapper 0x80000000 0 1 = (2147483648,0)",
    "wrapper 0x80000000 255 0 = (4294967295,0)",
    "expected 31 32 = 33",
    "rounds ⟨.setg,true,32,42,48⟩ = 48",
    "live ⟨.set,.signedForward⟩ 0 = true",
    "safe ⟨.setg,.unsignedForward⟩ ⟨1,0,16,16⟩ 16 = true",
    "selected ⟨.cpy,.signedReverse⟩ = 0",
    "(arm1 ⟨false,0,0⟩ ⟨100,1000,4,3⟩).next.total = 5",
    "(arm2 ⟨false,0,0⟩ ⟨100,1000,4,3⟩).next.dst = 99",
    "(arm3 ⟨false,0,0⟩ ⟨100,1000,4,3⟩).next.src = 1001",
    "(arm7 ⟨true,255,0⟩ ⟨100,0,4,3⟩).events.length = 3",
    "(arm9 ⟨false,0,0⟩ ⟨64,0,16,16⟩).events.length = 3",
    "addressTag 0x0f00000000000000 = 0",
    "period ⟨.cpyf,.unsignedForward⟩ ⟨17,16,0⟩ = 2",
    "period ⟨.cpy,.signedReverse⟩ ⟨16,19,0⟩ = 2",
    "offset ⟨.cpy,.signedReverse⟩ 8 1 = 1",
    "offset ⟨.cpyf,.signedForward⟩ 8 1 = 6",
    "(arm0 ⟨false,0,0⟩ ⟨100,1000,-4,-4⟩).events.head? = some (.load 1000)",
    "(arm1 ⟨false,0,0⟩ ⟨100,1000,4,4⟩).events.head? = some (.load 1004)",
    "(arm8 ⟨true,31,0⟩ ⟨128,0,-32,-32⟩).events[1]? = some (.tag 128 0)"]


def sequence(body,terms):
    for term in terms:
        check(term in body,"missing "+term)
        body = body.split(term,1)[1]


def a32_shifts(sail,c):
    check(sail["Bit"]=="function Bit(b) = b[0]","wrong source bit selector")
    names = build.A32["shifts"]
    tables = proof.paired_helpers("shifts",{k:sail[k] for k in names},
                                  {k:c[k] for k in [*names,"Bit","__id"]})
    return [[list(map(tuple,row)) for row in table] for table in tables]


def a32_wire(mode,wires,*inputs):
    name = "EffectA32Rows" if mode=="program" else "IntegratedBank"
    template = proof.HERE/"wire_tables"/(name+".lean.in")
    return proof.run_checker("reconciliation/wire_tables",[mode],
                             [serialized(wires),template.read_bytes(),*inputs]).decode()


def a32_project(key,sig,sail,c):
    _,code = proof.helper_sail("__body","function __body() = {"+sail+"}",":flat-s")
    generated = proof.helper_c(key,build.a32_reader("prepare",c.encode()).decode())
    return json.loads(build.a32_reader("project",serialized([key,sig,code,generated])))


def a32_controls(examples,helpers,library):
    changed = build.a32_bind("controls",[[bodies for _,_,bodies in examples],helpers])
    counts = Counter()
    for i,label,side,name,edit in changed:
        if name is None:
            key,sig,inputs = examples[i]
            args = [key,sig,*inputs]
            args[2+side] = edit
            check_body = a32_project
        else:
            args = list(helpers)
            args[side] = {**args[side],name:edit}
            check_body = build.a32_arithmetic if name=="AddWithCarry" else a32_shifts
        try:
            check_body(*args)
        except ValueError:
            counts[label] += 1
        else:
            raise ValueError("accepted "+label)
    try:
        shift.shift_runtime("repair",library["sail.c"]+b" ")
    except ValueError:
        counts["runtime"] += 1
    check(sum(counts.values())==357 and counts["runtime"]==1,"different mutation coverage")
    return counts


def a32_inputs(a):
    _,parent = proof.pinned(a.root/"execution-operands",proof.base.REPORT)
    _,site = proof.pinned(a.operands/"sites",proof.SITE_REPORT)
    _,ops = proof.pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    _,join = proof.pinned(a.inner/"join",proof.JOIN_REPORT)
    _,previous = proof.pinned(a.inner/"effects",proof.COUNT_REPORT)
    check(all(join[k]==v for k,v in site.items() if k.endswith(".lean") or
              k in ("labels.json","sites.json")) and all(parent[k]==site[k] for k in
              ("ExecutionRows.lean","ExecutionOperands.lean")),"different site dependencies")
    tree = a.packet/"inputs/new/arm-v9.4-a"
    pins = abi.source.pin.arm(tree,"new")[0]["inputs"]
    sources = {k:read(tree/k,12<<20,p).decode() for k,p in pins}
    decls,_ = abi.source_syntax(sources)
    check(abi.dec.MODEL==shift.MODEL,"wrong C model")
    model = build.original(a.arm)
    spans = abi.census.index(model)
    sigs = json.loads(ops["signatures.json"])
    bodies = {k:[decls[k].file,decls[k].pattern,decls[k].body,model[spans[k]].decode()]
              for k,v in sigs.items() if v["file"]==build.A32["file"]}
    selected = build.a32_bind("select",[sigs,bodies,json.loads(previous["targets.json"])])
    rows,examples = [],[]
    for key,sail_hash,c_hash in selected[0]:
        pair = bodies[key][2:]
        rows.append(dict(a32_project(key,sigs[key],*pair),sailBody=sail_hash,cBody=c_hash))
        examples.append((key,sigs[key],pair))
    tables = [json.loads(join[k+".json"]) for k in ("headers","labels","sites")]
    calls = build.a32_bind("bind",[rows,*tables,json.loads(parent["positions.json"]),
                                   json.loads(ops["sites.json"])])
    helpers = build.a32_helpers(sources,model,spans)
    names = build.A32["boundary"]+build.A32["unknown"]
    boundary = {k:model[spans["z"+k]].decode() for k in names}
    info = build.a32_bind("report",[selected,rows,helpers])
    info["boundary"] = build.a32_bind("boundary",boundary,"\n".join(sources.values()).encode())
    files = {k[:-5]:v.decode() for k,v in join.items() if k.endswith(".lean")}
    files.update({k:(proof.HERE/(k+".lean")).read_text() for k in build.A32["modules"]})
    return files,rows,calls,examples,helpers,info,build.a32_driver(model,rows)


def run_a32():
    """A32 data-processing effects and a separately checked Sail 0.19 shift runtime."""
    p = proof.parser(run_a32.__doc__)
    for name in ("operands","inner","object","gmp"):
        p.add_argument("--"+name,type=Path,required=name in ("operands","inner"))
    p.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    a = p.parse_args()
    if a.out and not (a.object and a.gmp and a.lean_bin):
        p.error("fresh replay requires --object, --gmp and --lean-bin")
    files,rows,calls,examples,helpers,report,driver = a32_inputs(a)
    addition,wires = build.a32_arithmetic(*helpers),a32_shifts(*helpers)
    files["EffectA32Rows"] = a32_wire("program",wires,serialized(rows),serialized(calls))
    library = shift.library(a.packet)
    patch = shift.shift_runtime("patch",library["sail.c"])
    changes = a32_controls(examples,helpers,library)
    pin = build.A32["report"]
    if a.archive:
        prior = json.loads(read(a.archive/"report.json",1<<20,pin))
        logs,programs = prior["logs"],prior["executables"]
    else:
        programs = {}
        with TemporaryDirectory() as tmp:
            logs = proof.base.dispatch_audit.replay(files,Path(tmp)/"proof",a.lean_bin.resolve(),1)
    audited = proof.validate(files,logs)
    check(len(files)==37 and audited==342,"different proof dependency count")
    data,native = {},{}
    for name in ("baseline","clamped"):
        raw,expected,counts,details = build.a32_cases(rows,name)
        patched = name=="clamped"
        check(counts==({"normal":77680,"pc":448,"blocked":28} if patched else
              {"normal":70319,"pc":448,"blocked":28,"regression":1,"excluded":7360}),
              "different native domain")
        key = name+".bin"
        if a.archive:
            observed = read(a.archive/key,16<<20)
        else:
            observed,programs[name] = shift.link(library,a.object,a.gmp.resolve(),
                                                 a.clang.resolve(),driver,raw,repaired=patched)
        verdict = build.a32_trial("compare",serialized(details),observed,expected)
        check(verdict==b"ok","A32 native disagreement")
        data[key] = observed
        native[name] = dict(counts=counts,inputs=digest(raw),bytes=len(observed))
    data.update({k+".lean":v.encode() for k,v in files.items()})
    data.update({"targets.json":serialized([r["target"] for r in rows]),"rows.json":serialized(rows),
                 "calls.json":serialized(calls),"addition.json":serialized(addition),
                 "wires.json":serialized(wires),"trial.c":driver,"arith-shiftr.patch":patch})
    report.update(model=abi.dec.MODEL,object=shift.OBJECT,signatures=abi.REPORT,
                  operands=proof.base.REPORT,sites=proof.SITE_REPORT,join=proof.JOIN_REPORT,
                  earlier=proof.COUNT_REPORT,file=build.A32["file"],targets=len(rows),excluded=build.A32["vmrs"],
                  calls=len(calls),programs=57,arguments=675,native=native,executables=programs,
                  runtime=shift.reset.NEW_RUNTIME,corrected=shift.SHIFT_FIXED,controls=changes,
                  normal_shifts=1025,rejected_rrx=255,modules=len(files),audited=audited,logs=logs,
                  files={k:digest(v) for k,v in data.items()})
    data["report.json"] = abi.serialize(report,pretty=True)
    proof.publish(a,pin,data)
    print("Checked 68 A32 targets, 146 conditional sites, 675 arguments,"
          " 1,025 shifts, 357 controls, 78,128 clamped native returns,"
          " 28 blocked constraints, one baseline ASR regression and",
          audited,"proof dependencies.",pin)


SCALAR_PLAN = Path(__file__).with_name("scalar_selection").joinpath("profile.json").read_bytes()
SCALAR = json.loads(SCALAR_PLAN)
SAMPLER = proof.HERE/"scalar_samples"
SCALAR_ENUMS = (SAMPLER/"enums.json").read_bytes()


def scalar_reader(mode,*inputs,trailing=()):
    return proof.run_checker("reconciliation/scalar_selection",[mode],
                             [SCALAR_PLAN,*inputs],trailing=trailing)


def scalar_bind(mode,rows,*inputs):
    return json.loads(scalar_reader(mode,serialized(rows),*inputs))


def scalar_calls(programs):
    return proof.run_checker("reconciliation/choice_trials",["calls"],[serialized(programs)])


def scalar_helpers(base,model,files,spans):
    names = json.loads((proof.HERE/"reply_tables/scalars.json").read_bytes())
    def source(bank):
        mode = "register-source" if bank else "scalar-source"
        keys = names["registers" if bank else "helpers"]
        data = [serialized(keys),base]+([model] if bank else [])
        return json.loads(proof.run_checker("reconciliation/reply_tables",[mode],data))
    def generated(keys):
        return {k:model[spans["z"+k]].decode() for k in keys}
    def compare(raw,compiled,bank):
        keys = [k for k in raw if compiled or k!="RBankSelect"]
        program = proof.helper_program(raw,keys,compiled,"scalar-prepare")
        return proof.helper_reply("scalar-bank" if bank else "scalar-helpers",[compiled,program])

    sail,c = source(False),generated(names["helpers"])
    bank,physical = source(True),generated(names["registers"]+names["generated"])
    a,b = build.a32_helpers(files,model,spans)
    add,_ = build.a32_arithmetic(a,b)
    data = [compare(sail,False,False),compare(c,True,False),compare(bank,False,True),
            compare(physical,True,True),add,sail,c,a,b,physical]
    rows,routes = scalar_bind("helpers",data,base)
    edits = scalar_bind("edits",[sail,{"z"+k:v for k,v in physical.items()}])
    for compiled,name,fragment,reason in edits:
        changed = {**physical,name[1:]:fragment} if compiled else {**sail,name:fragment}
        try:
            compare(changed,compiled,compiled)
        except ValueError as exc:
            check(str(exc)==reason,"wrong scalar refusal "+name)
        else:
            raise ValueError("accepted changed "+name)
    return rows,routes,len(edits)


def scalar_inputs(a,model,spans):
    _,forms = proof.pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    _,events = proof.pinned(a.effects/"graph",graph.REPORT)
    _,values = proof.pinned(a.effects/"values",graph.VALUE_REPORT)
    sigs = json.loads(forms["signatures.json"])
    names = {k for k in json.loads(events["keys.json"]) if not k.startswith("store ")}
    writes = set(json.loads(events["writes.json"]))
    programs = json.loads(values["targets.json"])
    inventory = read(a.integrated/"targets.csv",2<<20,SCALAR["inventory"])
    pool = json.loads(scalar_reader("pool",inventory))
    calls = scalar_calls({k:programs[k] for k in pool})
    selected = json.loads(scalar_reader("select",inventory,calls))
    src = a.packet/"inputs/new/arm-v9.4-a"
    files = {k:read(src/k,12<<20,pin).decode() for k,pin in abi.source.pin.arm(src,"new")[0]["inputs"]}
    base = files["src/v8_base.sail"].encode()
    enum = json.loads(SCALAR_ENUMS)
    carriers = abi.read("enums",[k for k,_ in enum],base,model)
    scalar_reader("ordinals",serialized([enum,carriers]))
    decls,_ = abi.source_syntax(files)
    bodies = {}
    def trace(key,text,compiled):
        sig = sigs[key]
        terms = graph.project(sig,names,writes,graph.body(text,compiled),compiled).normalized
        graph.scope(len(sig["parameters"]),terms)
        return terms
    for k in selected:
        s,c = decls[k].body,model[spans[k]].decode()
        bodies[k] = [sigs[k]["parameters"],s,c,trace(k,s,False),trace(k,c,True),programs[k]]
    index,wire = scalar_reader("readback",serialized([selected,bodies])).split(b"\n",1)
    rows,banks,edits = scalar_helpers(base,model,files,spans)
    return index,wire,rows,banks,edits


def scalar_execution(a,model,library,driver,raw):
    with TemporaryDirectory() as folder:
        obj = policy.verify_folder(a.build,model,library)
        exe = build.link(Path(folder),a.gmp,driver,obj,library,policy=True)
        run = subprocess.run([exe],input=raw,capture_output=True,cwd=folder,check=True,timeout=120)
        check(not run.stderr,"unexpected scalar diagnostics")
        return run.stdout


def scalar_lean(lean,modules,runner,raw,observed):
    with TemporaryDirectory() as folder:
        work = Path(folder)
        def command(*args):
            proc = subprocess.run([lean.resolve()/"lean","-j1","-s131072","-DwarningAsError=true",*args],
                                  cwd=work,env=dict(os.environ,LEAN_NUM_THREADS="1",LEAN_PATH=folder),
                                  capture_output=True,timeout=300)
            check(not proc.returncode and not proc.stderr,"scalar runner\n"+(proc.stdout+proc.stderr)[-1500:].decode())
            return proc.stdout
        for key,text in modules.items():
            (work/(key+".lean")).write_text(text)
            command("-o",key+".olean",key+".lean")
        (work/"ConcreteScalarRunner.lean").write_bytes(runner)
        (work/"inputs.bin").write_bytes(raw)
        (work/"outputs.bin").write_bytes(observed)
        return command("--run","ConcreteScalarRunner.lean")


def scalar_packet(a):
    model,lib,_,_ = policy.inputs(a.packet,a.arm)
    index,wire,helpers,banks,edits = scalar_inputs(a,model,abi.census.index(model))
    targets = json.loads(wire)
    shared = {k:program for k,_,program in targets}
    params = serialized([[k,args] for k,args,_ in targets])
    def sample(mode,*inputs):
        return proof.run_checker("reconciliation/scalar_samples",[mode],[params,*inputs])
    driver = sample("driver",(SAMPLER/"driver.c.in").read_bytes(),SCALAR_ENUMS,
                    shift.reset.abi(model).encode(),model)
    raw = sample("inputs")
    states = proof.run_checker("reconciliation/scalar_eval",[],[wire,SCALAR_ENUMS,raw])
    size = 272*192*len(targets)
    expected = states[:size]
    targets,info = scalar_bind("report",[json.loads(index),json.loads(states[size:]),
                                         json.loads(scalar_calls(shared))])
    modules = {k:(proof.HERE/(k+".lean")).read_text() for k in SCALAR["modules"]}
    modules["ConcreteScalarRows"] = proof.run_checker("reconciliation/scalar_rows",[],[wire]).decode()
    runner = (proof.HERE/"ConcreteScalarRunner.lean").read_bytes()
    observed = read(a.archive/"outputs.bin",16<<20) if a.archive else scalar_execution(a,model,lib,driver,raw)
    mismatch = json.loads(sample("difference",expected,observed))
    if mismatch:
        name,n,changes = mismatch
        raise ValueError((name,n,list(map(tuple,changes))))
    replay = read(a.archive/"execution.txt",1024) if a.archive else scalar_lean(
        a.lean_bin,modules,runner,raw,observed)
    check(replay==f"{info['states']} states matched\n".encode(),"wrong Lean replay")
    for i in range(len(SCALAR["post"])):
        control = scalar_reader("mismatch",serialized(list(shared)),expected,trailing=[str(i)])
        detail,changed = control.split(b"\n",1)
        check(sample("difference",expected,changed)==detail,"wrong scalar mismatch location")
        edits += 1
    info.update(inventory=SCALAR["inventory"],model=policy.MODEL,object=policy.OBJECT,policy=policy.REPORT,
                signatures=abi.REPORT,graph=graph.REPORT,values=graph.VALUE_REPORT,
                saturation=len(helpers["saturate"]),bankRoutes=len(banks["routes"]),mutations=edits)
    tables = dict(targets=targets,programs=shared,helperRows=helpers,banks=banks)
    blobs = {"driver.c":driver,"inputs.bin":raw,"outputs.bin":observed,
             "ConcreteScalarRunner.lean":runner,"execution.txt":replay}
    return modules,tables,info,blobs


def run_scalars():
    parser = argparse.ArgumentParser(description="Check the scalar execution projections and post-states.")
    for name in ("packet","arm","effects","integrated","lean-bin","gmp","build"):
        parser.add_argument("--"+name,type=Path,required=name in ("packet","arm","effects","integrated"))
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    a = parser.parse_args()
    check(all(bool(arg)==bool(a.out) for arg in (a.lean_bin,a.gmp,a.build)),
          "use --lean-bin --build and --gmp only with --out")
    modules,tables,info,blobs = scalar_packet(a)
    print(info["targets"],"integer bodies,",info["states"],"post-states",flush=True)
    proof.seal(a,SCALAR["report"],modules,tables,info,SCALAR["imports"],SCALAR["negative"],blobs)


MEMORY_DIR = Path(__file__).with_name("memory_receipt")
MEMORY_PLAN = read(MEMORY_DIR/"profile.json",16384,"824fa6f14e090512d1bcb72e40c840423845531dd7a581ab17a7da9270bd4cb3")
MEMORY = json.loads(MEMORY_PLAN)
OBSERVER = proof.HERE/"mops_observer"
CHOICE_PLAN = read(proof.HERE/"overlap_choices/claims.json",65536,MEMORY["claims"])


def memory_reader(mode,*data):
    return audit.invoke("memory_receipt",[mode],MEMORY_PLAN,*data)


def memory_dispatch(mode,*data):
    return audit.invoke("mops_dispatch",[mode],*data)


def memory_function(name,sail):
    return audit.invoke("mops_dispatch",["function",name],sail)


def memory_equations(tables):
    files = {}
    for name,mode,key in (("IntegratedMemoryExtracted","setup-lean","effects"),
                          ("IntegratedMemoryGate","gate-lean","resume")):
        template = read(proof.HERE/"mops_setup"/(name+".lean.in"),65536)
        files[name] = audit.invoke("mops_setup",[mode],tables[key],template).decode()
    return files


def memory_tables(a,model):
    _,prior = proof.pinned(a.effects/"mops",build.MOPS["report"])
    root = a.packet/"inputs/new/arm-v9.4-a"
    inputs = dict(abi.source.pin.arm(root,"new")[0]["inputs"])
    sail,mem,stubs = (read(root/name,12<<20,inputs[name]) for name in
                      ("src/instrs64.sail","src/mem.sail","src/stubs.sail"))
    groups,misses,roots = audit.read_source(root)
    spans = abi.census.index(model)
    def body(key):
        return model[spans[key]]
    def definitions(keys):
        return {k:body(k).decode() for k in keys}
    group = "A64_LoadStore"
    raw,miss = audit.dispatch_unit(group,body("z__Decode"+group))
    first,last = audit.dispatch_unit("A64",body("z__DecodeA64"))
    rows = groups[group]
    routes = memory_reader("routes",[rows,audit.converted(raw),misses[group],miss,
                                     roots["A64"],audit.converted_routes(first),last])
    decoders = definitions(row.target for row in rows if "mcpymset" in row.target)
    labels,selectors = json.loads(memory_dispatch("labels",sail,rows,prior["sites.json"],decoders))
    opcodes = audit.invoke("mops_trials",["opcodes"],selectors)
    words = json.loads(memory_dispatch("paths",routes,rows,selectors,opcodes))
    helpers = definitions(json.loads(memory_dispatch("names")))
    choices = json.loads(memory_dispatch("choices",mem,stubs,helpers,model))
    effects,gates = [],[]
    for kind,target in zip(("cpy","cpyf","set","setg"),build.MOPS["targets"],strict=True):
        src = memory_function(target,sail)
        def setup(mode,data):
            return json.loads(audit.invoke("mops_setup",[mode,kind],data))
        start,gate = setup("source",src)
        effects.append(setup("extract",body(target)) | {"source":start})
        gates.append(setup("evaluate",body(target)) | {"source":gate})
    return selectors,dict(sites=labels,words=words,effects=effects,resume=gates,choices=choices)


def memory_source(model,template="driver.c.in"):
    abi_text = shift.reset.abi(model).encode()
    return audit.invoke("mops_observer",["driver"],read(OBSERVER/template,16384),abi_text,model)


def memory_observer(rts):
    return audit.invoke("mops_observer",["instrument"],read(OBSERVER/"access.c.in",16384),rts)


def memory_link(folder,gmp,driver,obj,files,observer,*,policy=False):
    build.link(folder,gmp,driver,obj,files,policy=policy).rename(folder/"clean")
    check(observer==memory_observer(files["rts.c"]),"observer drift")
    (folder/"rts.c").write_bytes(observer)
    build.link_trial(folder,gmp,(),"monitored")
    return {k:digest((folder/k).read_bytes()) for k in ("clean","monitored")}


def framed(data):
    return len(data).to_bytes(8,"little")+data


def memory_replies(packet,trials,replies,failure):
    # The archived runtime controls include the first 240 characters
    # of the old host's exception. Preserve that display on a mismatch.
    try:
        memory_reader("compare",packet,replies)
    except ValueError as exc:
        message = str(exc).splitlines()[0]
        match = re.fullmatch(r"(?:combined|policy) (clean state|monitored state|access) trial (\d+) (record .*)",message)
        if not match:
            if failure:
                raise failure from exc
            raise
        label,index,detail = match.groups()
        if label=="monitored state":
            raise ValueError("different architectural observations") from exc
        row = trials[int(index)]
        names = "kind option config tag registers dst count src flags stages label width".split()
        values = [f"{k}={tuple(row[k]) if isinstance(row[k],list) else row[k]!r}" for k in names]
        raise ValueError(f"{label.split()[-1]} Trial({', '.join(values)}) {detail}") from exc
    if failure:
        raise failure


def memory_collect(selectors,words,folders,workers=3):
    packet = audit.invoke("mops_trials",["generate"],selectors,words)
    header,lean = memory_reader("prepare",packet).split(b"\n",1)
    ranges,meta,report,jobs = json.loads(header)

    # Workers transport exactly the planned input to each pair of links.
    # Keep replies in schedule order, including empty event transcripts.
    def run(job):
        profile,start,end = job
        folder = folders[profile]
        dest = folder/f"events-{get_ident()}"
        def call(name,*args):
            proc = subprocess.run([folder/name,*args],input=packet[start:end],cwd=folder,
                                  capture_output=True,timeout=5)
            check(not proc.returncode and not proc.stderr,f"{name} {proc.returncode} {proc.stderr[:160]!r}")
            return framed(proc.stdout)
        observed = call("monitored",dest)
        clean = call("clean")
        events = framed(dest.read_bytes())
        dest.unlink()
        return clean+observed+events

    if folders:
        replies = bytearray()
        failure = None
        with ThreadPoolExecutor(max_workers=workers) as pool:
            try:
                for chunk in pool.map(run,jobs):
                    replies.extend(chunk)
            except (ValueError,OSError,subprocess.SubprocessError) as exc:
                # A prior mismatch takes precedence over a later failed launch.
                failure = exc
        memory_replies(packet,meta["trials"],bytes(replies),failure)
    blobs = {k:packet[a:b] for k,(a,b) in ranges.items()}
    return blobs,meta["trials"],report,lean.decode()


def memory_run(a):
    check(a.jobs is None,"use --jobs only with --choices")
    check(all(bool(v)==bool(a.out) for v in (a.lean_bin,a.gmp,a.build,a.policy_build)),
          "use --build --policy-build --gmp and --lean-bin with --out")
    check((build.REPORT,policy.REPORT,build.MOPS["report"],[build.OBJECT,policy.OBJECT])==
          (MEMORY["combined"],MEMORY["policy"],MEMORY["previous"],MEMORY["objects"]),
          "different memory parents")
    model,lib,_ = build.inputs(a.packet,a.arm)
    rules = policy.select(policy.source(a.packet)[0])
    changed,_ = policy.apply(model,rules)
    check(digest(changed)==policy.MODEL and
          rules["Unpredictable_MOPSOVERLAP31"]=="Constraint_UNDEF","wrong MOPS policy")
    selectors,tables = memory_tables(a,model)
    driver = memory_source(model)
    check(driver==memory_source(changed),"different observation ABI")
    observer = memory_observer(lib["rts.c"])
    with TemporaryDirectory() as tmp:
        folders = {}
        if a.out:
            fresh,files,obj = build.load(a.build)
            check(fresh==model and files==lib,"combined input drift")
            second = policy.verify_folder(a.policy_build,changed,lib)
            for name,pins in MEMORY["links"].items():
                folder = Path(tmp).resolve()/name
                folder.mkdir()
                use_policy = name=="policy"
                links = memory_link(folder,a.gmp,driver,second if use_policy else obj,lib,observer,
                                    policy=use_policy)
                check(links==pins,"different native link "+str(links))
                folders[name] = folder
        blobs,tables["trials"],report,observed = memory_collect(selectors,tables["words"],folders)
    print("Memory",report["counts"],"distinct setup outcomes",report["samples"],flush=True)
    files = {n:(proof.HERE/(n+".lean")).read_text() for n in ("IntegratedMemory","IntegratedMemorySetup")}
    generated = memory_equations(tables)
    files["IntegratedMemoryExtracted"] = generated["IntegratedMemoryExtracted"]
    files["IntegratedMemoryObserved"] = observed
    files["IntegratedMemoryResume"] = (proof.HERE/"IntegratedMemoryResume.lean").read_text()
    files["IntegratedMemoryGate"] = generated["IntegratedMemoryGate"]
    proof.seal(a,MEMORY["report"],files,tables,report,MEMORY["imports"],MEMORY["controls"],
               blobs|{"driver.c":driver,"observer.c":observer})


def choice_samples():
    return json.loads(audit.invoke("overlap_choices",["samples"]))


def choice_inputs(packet,arm,integrated):
    from decode_bodies import closure
    check((policy.MODEL,policy.OBJECT,build.RUNTIME,proof.STAGES["policy"]["report"],policy.CONSTRAINT_REPORT)==
          (MEMORY["constrained"],MEMORY["objects"][1],MEMORY["runtime"],MEMORY["inner"],MEMORY["constraints"]),
          "different choice parents")
    model,runtime,_,rules = policy.inputs(packet,arm)
    patch,variant = audit.invoke("overlap_choices",["edit"],rules,model).split(b"\n",1)
    check(digest(variant)==MEMORY["variant"],"policy edit drift")
    _,rows = proof.pinned(integrated/"constraints",policy.CONSTRAINT_REPORT)
    _,inner = proof.pinned(integrated/"lookup",proof.STAGES["policy"]["report"])
    raw = audit.read_source(packet/"inputs/new/arm-v9.4-a")
    gen = audit.read_generated(model)
    audit.paired("compare",raw,gen)
    check(gen==audit.read_generated(variant),"unexpected dispatch edit")
    data = [json.loads(rows[k+".json"]) for k in ("keys","values","guards")]
    uses = audit.invoke("overlap_choices",["bind"],[*data,raw[0]["A64_LoadStore"]],
                        inner["InnerJoinRows.lean"],inner["PathRows.lean"])
    parents = {k[:-5]:v.decode() for data in (rows,inner)
               for k,v in data.items() if k.endswith(".lean")}
    parents.update(audit.paired("modules",raw,gen))
    for k in ("Dispatch","SailFields","SemanticsChoices"):
        parents[k] = (proof.HERE/(k+".lean")).read_text()
    files = closure(parents,"SemanticsChoices")
    driver = memory_source(model,"choices.c.in")
    check(driver==memory_source(variant,"choices.c.in"),"driver ABI differs")
    artifacts = {"choices.patch":json.loads(patch).encode(),"trial.c":driver,
                 "observations.json":serialized(choice_samples()),
                 "SemanticsChoices.lean":files["SemanticsChoices"].encode()}
    modules = {name:digest(text.encode()) for name,text in files.items()}
    report = json.loads(memory_reader("choice",CHOICE_PLAN,uses,modules))
    return files,artifacts,report,model,variant,runtime


def choice_native(folder,gmp,driver,obj,runtime,expected):
    trials = audit.invoke("overlap_choices",["trials"],expected)
    folder.mkdir()
    for name,data in {**runtime,"trial.c":driver,"armv9.o":obj}.items():
        (folder/name).write_bytes(data)
    exe = build.link_trial(folder,gmp,(),"trial")
    replies = []
    for word in json.loads(trials):
        proc = subprocess.run([exe,word],cwd=folder,capture_output=True,check=True,timeout=30)
        replies.extend([framed(proc.stdout),framed(proc.stderr)])
    memory_reader("resets",trials,b"".join(replies))
    return digest(exe.read_bytes())


def choice_links(root,a,model,variant,runtime,artifacts):
    parent = policy.verify_folder(a.policy_build,model,runtime)
    alt = root/"variant"
    alt.mkdir()
    (alt/"armv9.c").write_bytes(variant)
    for name,data in runtime.items():
        if name.endswith(".h"):
            (alt/name).write_bytes(data)
    gmp = a.gmp.resolve()
    subprocess.run(["/usr/bin/clang","-I",gmp/"include","-DHAVE_SETCONFIG","-O0",
                    "-w","-Dmain=armv9main","-c","armv9.c"],cwd=alt,check=True)
    other = read(alt/"armv9.o",128<<20,MEMORY["alternate_object"])
    cases = json.loads(artifacts["observations.json"])
    return {k:choice_native(root/k,gmp,artifacts["trial.c"],obj,runtime,cases[k]) for k,obj in
            [("policy",parent),("alternate",other)]}


def choices_run(a):
    check(not a.build and all(bool(v)==bool(a.out) for v in (a.lean_bin,a.policy_build,a.gmp)),
          "use --policy-build, --gmp and --lean-bin only for a fresh run")
    files,artifacts,report,model,variant,runtime = choice_inputs(a.packet,a.arm,a.choices)
    if a.archive:
        receipt = json.loads(read(a.archive/"report.json",1<<20,MEMORY["choice"]))
        logs,links = receipt["logs"],receipt["executables"]
    else:
        with TemporaryDirectory() as tmp:
            root,lean = Path(tmp).resolve(),a.lean_bin.resolve()
            logs = audit.replay(files,root/"proof",lean,a.jobs or 3)
            proof.reject(root/"proof",lean,json.loads(CHOICE_PLAN)["imports"],report["negative"])
            links = choice_links(root,a,model,variant,runtime,artifacts)
    ids = {k:digest(v) for k,v in artifacts.items()}
    record = memory_reader("seal",[report,proof.validate(files,logs),logs,links,ids])
    proof.publish(a,MEMORY["choice"],artifacts|{"report.json":serialized(json.loads(record))})
    if a.archive:
        print("Authenticated policy choice proof and 10 reset trials. No Lean or native execution.")
    else:
        print("Replayed 80 modules, 9 controls and 10 reset trials.")


def run_memory():
    p = argparse.ArgumentParser(description="Run or authenticate reset-to-MOPS or LDPOVERLAP trials for Armv9.4-A.")
    for name in ("packet","arm","build","policy-build","gmp","lean-bin"):
        p.add_argument("--"+name,type=Path,required=name in ("packet","arm"))
    kind = p.add_mutually_exclusive_group(required=True)
    kind.add_argument("--effects",type=Path,help="effect packet for reset-to-MOPS trials")
    kind.add_argument("--choices",type=Path,help="integrated packet for LDPOVERLAP trials")
    p.add_argument("--jobs",type=int,choices=range(1,6))
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    a = p.parse_args()
    if a.choices:
        return choices_run(a)
    return memory_run(a)


def arithmetic(runtime,model,spans):
    check(shift.shift_runtime("validate",runtime)==b"ok",
          "different repaired helper")
    text = runtime.decode()
    sequence(text,[
        "void CREATE(lbits)(lbits *rop)",
        "rop->bits = (mpz_t *)sail_malloc(sizeof(mpz_t));",
        "mpz_init(*rop->bits);","void RECREATE(lbits)(lbits *rop)",
        "mpz_set_ui(*rop->bits, 0);","void CONVERT_OF(lbits, sbits)(",
        "mpz_set_ui(*rop->bits, op.bits & safe_rshift(UINT64_MAX, 64 - op.len));",
        "sbits CONVERT_OF(sbits, lbits)(","rop.bits = mpz_get_ui(*op.bits);",
        "fbits safe_rshift(","if (n >= 64) {","return 0ul;","return x >> n;"])
    calls = {}
    for name,s in spans.items():
        body = model[s]
        if b"arith_shiftr(" not in body:
            continue
        dst,src,amt = re.findall(r"arith_shiftr\(&(\w+), (\w+), (\w+)\);",body.decode())[0]
        check(len({src,dst,amt})==3 and body.count(b"arith_shiftr(")==1,"shift operands")
        steps = []
        if name=="zASR_C":
            check(src=="zx" and amt=="zshift","ASR_C operands")
        else:
            steps += ["RECREATE(lbits)(&"+src+");","CONVERT_OF(lbits, sbits)(&"+src+","]
        steps += ["RECREATE(lbits)(&"+dst+");",f"arith_shiftr(&{dst}, {src}, {amt});",
                  ("COPY(lbits)(&((&zgsz355)->ztup0), "+dst+");" if name=="zASR_C" else
                   "CONVERT_OF(sbits, lbits)("+dst+", true);")]
        sequence(body.decode(),steps)
        calls[name] = dict(dst=dst,src=src,amount=amt,body=digest(body))
    check(len(calls)==model.count(b"arith_shiftr(")==8,"ASR coverage")
    # Source and destination must occupy distinct initialized allocations.
    # Static sites identify the scratch slots. Non-aliasing is still a
    # storage/ABI hypothesis, including for the formal parameter of ASR_C.
    slots = [r[k] for r in calls.values() for k in ("dst","src") if r[k]!="zx"]
    check(len(set(slots))==len(slots)==15,"scratch identifiers")
    ids = rb"(" + b"|".join(k.encode() for k in slots) + rb")"
    for regex in (rb"^lbits "+ids+rb";$",rb"^  CREATE\(lbits\)\(&"+ids+rb"\);$",
                  rb"^  KILL\(lbits\)\(&"+ids+rb"\);$"):
        found = re.findall(rb"\n"+regex[1:],model,re.M)
        check(sorted(found)==sorted(k.encode() for k in slots),"lbits lifecycle")
    # Every static use is accounted for by the three lifecycle lines and
    # the three operations checked above (recreate, conversion or copy, shift).
    uses = Counter(re.findall(ids+rb"\b",model))
    check(uses=={k.encode():6 for k in slots},"extra shift scratch reference")
    return calls


def stubs(files,model,spans):
    for k,temp,arg,dst in zip(build.MOPS["choices"],["zghz329000","zghz329011"],
                             ["CONVERT_OF(sail_int, mach_int)(&zghz329000, INT64_C(1));",
                              "COPY(sail_int)(&zghz329011, zAlignSizze);"],
                             ["zcbz35786","zcbz35824"],strict=True):
        sequence(model[spans[k]].decode(),["RECREATE(sail_int)(&"+temp+");",arg,
                 "COPY(sail_int)((*(&"+dst+")), "+temp+");"])
    check(("function AArch64_AllocationTagFromAddress tagged_address = {\n"
           "    return(tagged_address[59 .. 56])\n}") in files["src/v8_base.sail"] and
          b"safe_rshift(UINT64_MAX, 64 - 4) & (ztagged_address >> INT64_C(56))"
          in model[spans["zAArch64_AllocationTagFromAddress"]],"tag bits")
    for name in ("CPYSizeChoice","SETSizeChoice"):
        check("return(__UNKNOWN_integer())" in memory_function("z"+name,files["src/stubs.sail"].encode()).decode(),
              "source choice")
    return build.choice_alignment(model,spans)


LOOPS = "reconciliation/mops_loops"


def loop_rows(mode,index,program):
    return json.loads(proof.run_checker(LOOPS,[mode,str(index)],[serialized(program)]))


def loop_lean(arms):
    template = (proof.HERE/"mops_loops/IntegratedRows.lean.in").read_bytes()
    return proof.run_checker(LOOPS,["lean"],[serialized(arms),template]).decode()


def projections(a,model,spans,files):
    _,signatures = proof.pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    _,graphdata = proof.pinned(a.effects/"graph",graph.REPORT)
    _,parent = proof.pinned(a.effects/"values",graph.VALUE_REPORT)
    sigs = json.loads(signatures["signatures.json"])
    names = {q for q in json.loads(graphdata["keys.json"]) if not q.startswith("store ")}
    writes = set(json.loads(graphdata["writes.json"]))
    check((len(names),len(writes))==(460,48),"event dictionary")
    decls,_ = abi.source_syntax(files)
    original = json.loads(parent["targets.json"])
    programs,rows,pins = {},[],{}
    for i,key in enumerate(build.MOPS["targets"]):
        sig = sigs[key]
        src = decls[key].body
        dst = model[spans[key]].decode()
        pins[key] = dict(sail=digest(src.encode()),c=digest(dst.encode()))
        for c,text in [(False,src),(True,dst)]:
            terms = graph.project(sig,names,writes,graph.body(text,c),c).normalized
            graph.scope(len(sig["parameters"]),terms)
            program = json.loads(serialized(terms))
            check(program==original[key],"different terms in "+key)
            # Keep the earlier size-choice and memory-width audit independent.
            build.choice_bindings(program,i)
            projected = loop_rows("rows",i,program)
            if c:
                check(program==programs[key] and projected==rows[-len(projected):],
                      "different loop transition")
            else:
                programs[key] = program
                rows.extend(projected)
    return programs,rows,pins


def candidates(a):
    model,lib,patches = build.inputs(a.packet,a.arm)
    spans = abi.census.index(model)
    _,data = proof.pinned(a.effects/"mops",build.MOPS["report"])
    am,prior = proof.pinned(a.effects/"a32",build.A32["report"])
    check(data["choices.patch"]==patches["choices.patch"] and
          prior["arith-shiftr.patch"]==patches["arith-shiftr.patch"] and
          am["model"]==abi.dec.MODEL,"wrong repairs")
    src = a.packet/"inputs/new/arm-v9.4-a"
    files = {k:read(src/k,12<<20,pin).decode() for k,pin in abi.source.pin.arm(src,"new")[0]["inputs"]}
    calls = arithmetic(lib["sail.c"],model,spans)
    chain = stubs(files,model,spans)
    sail,helpers = build.a32_helpers(files,model,spans)
    wires = a32_shifts(sail,helpers)
    check(serialized(wires)==prior["wires.json"],"different shift selectors")
    _,setup_tables = memory_tables(a,model)
    programs,arms,pins = projections(a,model,spans,files)
    controls = [row for i,key in enumerate(build.MOPS["targets"])
                for row in loop_rows("controls",i,programs[key])]
    revised,_ = policy.apply(model,policy.select(policy.source(a.packet)[0]))
    check(digest(revised)==policy.MODEL,"different constraint profile")
    changed = abi.census.index(revised)[policy.CALL]
    before = spans[policy.CALL]
    check(model[:before.start]==revised[:changed.start] and
          model[before.stop:]==revised[changed.stop:],"unrelated policy change")
    generated = memory_equations(setup_tables)
    generated["IntegratedRows"] = loop_lean(arms)
    generated["IntegratedBank"] = a32_wire("bind",wires,prior["EffectA32Rows.lean"])
    tables = dict(targets=programs,steps=arms,controls=controls,shifts=calls,pins=pins,
                  alignment=chain,setup=setup_tables["effects"],resume=setup_tables["resume"])
    info = dict(build=build.REPORT,model=build.MODEL,object=build.OBJECT,runtime=shift.SHIFT_FIXED,
                policy=policy.REPORT,policyModel=policy.MODEL,policyObject=policy.OBJECT,
                a32=build.A32["report"],graph=graph.REPORT,values=graph.VALUE_REPORT,mops=build.MOPS["report"],
                signatures=abi.REPORT,targets=len(programs),loops=8,tagLoops=2,arms=len(arms),
                asrSites=len(calls),asrAmounts=len(wires[0][2]),selectors=33*len(wires[0][2]),
                mutations=len(controls))
    return generated,tables,info


def main():
    a = proof.options(__doc__,["packet","arm","effects"])
    generated,tables,info = candidates(a)
    files = {k:(proof.HERE/(k+".lean")).read_text() for k in FILES}
    check(not files.keys() & generated.keys(),"duplicate module")
    print("Models",info["targets"],"arms",info["arms"],"negative edits",info["mutations"],
          flush=True)
    proof.seal(a,REPORT,files|generated,tables,info,IMPORTS,FALSE)


if __name__=="__main__":
    if sys.argv[1:2]==["--run-memory"]:
        del sys.argv[1]
        run_memory()
    elif sys.argv[1:2]==["--run-scalars"]:
        del sys.argv[1]
        run_scalars()
    elif sys.argv[1:2]==["--run-a32"]:
        del sys.argv[1]
        run_a32()
    else:
        main()
