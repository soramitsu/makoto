"""Independent full-bank and ordered byte-memory comparison on direct Sail/C sequences."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import concrete_replay as replay
import operand_proofs as proof
from concrete_replay import check,read,digest,policy,regen,serialized

REPORT = "0bcadc7377ef5e99b2a23378bee2ac8a02a3a767d8f4cb17ff07084a77218f60"


HERE = Path(__file__).resolve().parent
TRIALS = "reconciliation/closure_trials"


def generate(a):
    model,runtime,_,_ = policy.inputs(a.packet,a.arm)
    programs = json.loads(read(a.effects/"values/targets.json",64<<20,replay.PROGRAMS))
    sigs = json.loads(read(a.arm/"compiler/execution-formals/signatures.json",32<<20,replay.FORMALS))
    check(len(sigs)==2573,"signature count")
    programs = {k:programs.get(k,[]) for k in sorted(sigs)}
    source = policy.source(a.packet)[1]
    types = model[:model.index(b"unit zexecute_")]
    raw = replay.trace_driver("direct",model,source,programs,sigs)
    projection = json.loads(replay.bank_schema(types,source)) | {"targets":len(sigs)}
    data = proof.run_checker(replay.INITIAL,["full"],[
        raw,model,source.encode(),serialized(projection),(HERE/"closure_run.c").read_bytes()])
    keys,driver = data.split(b"\n",1)
    return model,runtime,driver,list(json.loads(keys)),programs,sigs


def prepare(a,programs,sigs):
    direct = replay.requests_for("supplement",programs,sigs,programs)
    data = [serialized(list(programs)),direct]
    for folder,pin in (("replay",replay.REPORT),("supplement",replay.SUPPLEMENT)):
        root = a.concrete/folder
        report = json.loads(read(root/"report.json",1<<20,pin))
        data.extend(read(root/k,64<<20,report["files"][k]) for k in ("direct.log","cases.bin","c-memory.txt"))
    full,schedule,image = json.loads(proof.run_checker(TRIALS,["plan"],data))
    return full,dict(image),schedule


def encode(full,image,schedule):
    plan = [full,schedule,list(image.items())]
    return proof.run_checker(TRIALS,["wire"],[serialized(plan),serialized(replay.MODES)])


def image_bytes(image):
    return proof.run_checker(TRIALS,["image"],[serialized(list(image.items()))])


def reduce_bank(plain,keys,full,schedule):
    data = proof.run_checker(TRIALS,["reduce"],[
        serialized([full,schedule]),serialized(replay.MODES),serialized(keys),plain])
    return data.split(b"\0",1)


def plugin():
    return proof.run_checker(TRIALS,["plugin"],[replay.plugin(),(HERE/"closure_state.ml").read_bytes()])


def instrument(rts):
    return proof.run_checker(TRIALS,["observe"],[
        replay.ram_instrument(rts),(HERE/"closure_trials/Observer.c.in").read_bytes()])


def native(work,a,model,runtime,driver,inputs):
    obj = policy.verify_folder(a.build,model,runtime)
    exe = policy.build.link(work,a.gmp,driver,obj,runtime,policy=True)
    run = subprocess.run([exe,"plain"],cwd=work,input=inputs,capture_output=True,timeout=900,check=True)
    check(not run.stderr and not run.stdout,"C diagnostics")
    plain = read(work/"plain",512<<20)
    (work/"rts.c").write_bytes(instrument(runtime["rts.c"]))
    observed = policy.build.link_trial(work,a.gmp,(),"observed")
    run = subprocess.run([observed,"observed.txt"],cwd=work,input=inputs,capture_output=True,
                         timeout=900,check=True)
    check(not run.stderr and read(work/"observed.txt",512<<20)==plain,"observer changed bank")
    return plain,run.stdout


def controls(seeds,bank):
    data = proof.run_checker(TRIALS,["controls"],[seeds,bank])
    reasons,requests = data.split(b"\n",1)
    return requests,json.loads(reasons)


def sail_run(a,work,seeds,bank,image):
    root = work/"arm-v9.4-a"
    root.mkdir()
    arm = regen.arm_info(a.packet/"inputs/new/arm-v9.4-a", "new", root)
    regen.stage_library(a.packet/"inputs/releases/sail-0.19.tbz",work/"lib")
    check(not any((p/"sail_config.json").exists() for p in (root,*root.parents)),"implicit config")
    files = {"compare.ml":plugin(),"bank":bank,"seeds.txt":seeds,"image":image}
    if a.memo:
        files["z3_problems"] = read(a.memo,8<<20,replay.MEMO)
    for k,v in files.items():
        (root/k).write_bytes(v)
    (work/"z3").symlink_to(a.z3.resolve(strict=True))
    switch = a.switch.resolve(strict=True)
    env = dict(os.environ,SAIL_DIR=str(work),SAIL_PLUGIN_DIR=str(switch/"share/libsail/plugins"),
               PATH=os.pathsep.join([str(work),str(switch/"bin"),os.environ["PATH"]]),LC_ALL="C")
    version = subprocess.check_output(["sail","-version"],cwd=root,env=env)
    check(version.startswith(b"Sail 0.19.0"),"Sail version")
    subprocess.run(["ocamlfind","ocamlopt","-package","libsail","-shared","-o",
                    "compare.cmxs","compare.ml"],cwd=root,env=env,check=True)
    cmd = ["sail","--plugin","./compare.cmxs","-memo_z3","-concrete",*regen.arguments(arm)[8:-2]]
    with (work/"sail.log").open("wb") as out:
        result = subprocess.run(cmd,cwd=root,env=env,stdout=out,stderr=subprocess.STDOUT)
    check(result.returncode==0,"Sail failed\n"+(work/"sail.log").read_text()[-1600:])
    return tuple(read(root/k,8<<20) for k in ("independent","traffic"))


def expand(seeds,bank,keys,full,schedule):
    return json.loads(proof.run_checker(TRIALS,["expand"],[
        serialized([full,schedule]),serialized(replay.MODES),serialized(keys),seeds,bank]))


def memory(log,schedule,image,*,atomic=False):
    mode = "atomic-memory" if atomic else "memory"
    data = proof.run_checker(TRIALS,[mode],[serialized([schedule,list(image.items())]),log])
    counts,rows = data.split(b"\n",1)
    return json.loads(counts),rows,proof.run_checker("reconciliation/ram_trials",["serialize"],[rows])


def assemble(driver,runtime,keys,full,image,schedule,seeds,bank,raw_sha,log,verdicts,traffic):
    actual,ordered,changes = expand(seeds,bank,keys,full,schedule)
    check(actual==raw_sha,"incomplete state recovery")
    requests,reasons = controls(seeds,bank)
    totals = json.loads(proof.run_checker(TRIALS,["verdicts"],[serialized(ordered),verdicts]))
    counts,_,data = memory(log,schedule,image)
    independent = traffic.splitlines(keepends=True)
    check(len(independent)==len(ordered)+len(reasons) and
          b"".join(independent[:len(ordered)])==data,"external RAM disagreement")
    files = {"seeds.txt":seeds,"bank.txt":bank,"image.txt":image_bytes(image),
             "verdicts.txt":verdicts,"native.txt":log,"sail.txt":traffic,"memory.txt":data,
             "registers.json":serialized(keys),"programs.json":serialized(schedule)}
    report = dict(model=policy.MODEL,object=policy.OBJECT,driver=digest(driver),target=digest(plugin()),
                  observed=digest(instrument(runtime["rts.c"])),entries=digest(requests),
                  inputs=digest(encode(full,image,schedule)),native=actual,
                  files={k:digest(v) for k,v in files.items()},controls=reasons,programs=len(schedule),
                  outcomes=dict(Counter(ordered)),ram=counts,registers=len(keys),changes=changes,
                  initial_bytes=len(image),comparisons=len(ordered)*len(keys),interpreter=dict(totals))
    print(len(ordered),"executions",report["comparisons"],"register comparisons",counts,flush=True)
    files["report.json"] = serialized(report)
    return files


STORAGE = HERE/"storage_trials"


def storage_samples():
    raw = proof.run_checker("reconciliation/storage_trials",["probe"],[])
    check(len(raw)==6240*(24+10),"storage corpus size")
    return raw[:6240*24],raw[6240*24:]


def storage_native(a,source,inputs):
    if a.archive:
        return read(a.archive/"probe.bin",1<<20)
    model,runtime,_,_ = policy.inputs(a.packet,a.arm)
    obj = policy.verify_folder(a.build,model,runtime)
    with TemporaryDirectory() as tmp:
        exe = policy.build.link(Path(tmp),a.gmp,source,obj,runtime,policy=True)
        result = subprocess.run([exe],input=inputs,capture_output=True,check=True,timeout=60)
        check(not result.stderr,"storage probe diagnostics")
        return result.stdout


def check_storage(a):
    check(bool(a.lean_bin)==bool(a.out) and (a.archive or a.gmp and a.build),"supply fresh paths")
    plan = json.loads((STORAGE/"proof.json").read_bytes())
    obs = json.loads(read(a.execution/"report.json",1<<20,REPORT))
    image,data = [read(a.execution/k,2<<20,obs["files"][k]) for k in ("image.txt","memory.txt")]
    driver = (HERE/"closure_storage.c").read_bytes()
    inputs,reference = storage_samples()
    measured = storage_native(a,driver,inputs)
    check(measured==reference,"RAM and tag probe")
    bad = {k:proof.run_checker("reconciliation/storage_trials",[k],[data]) for k in plan["edits"]}
    check(len(set([data,*bad.values()]))==8,"redundant control")
    files = {k:(HERE/(k+".lean")).read_text() for k in plan["modules"]}
    runner = (HERE/"ClosureRunner.lean").read_bytes()
    out = replay.ram_executable(a,files,"ClosureRunner.lean",runner,{"image":image,"valid":data},bad)
    check(out==b"accepted 27818\n"+b"rejected\n"*len(bad),"RAM execution "+repr(out))
    _,runtime,_,_ = policy.inputs(a.packet,a.arm)
    changes = proof.run_checker("reconciliation/storage_trials",["inspect"],
                                [runtime["rts.c"],(STORAGE/"Layout.c.in").read_bytes()])
    info = dict(changed_loops=int(changes),runtime=policy.build.RUNTIME["rts.c"],
                object=policy.OBJECT,execution=REPORT,probe=len(inputs)//24,driver=digest(driver),
                inputs=digest(inputs),ram=digest(data),image=digest(image),
                mutations={k:digest(v) for k,v in bad.items()})
    proof.seal(a,plan["report"],files,{},info,plan["imports"],plan["controls"],
               {"ClosureRunner.lean":runner,"execution.txt":out,"probe.bin":measured})


ATOMIC = HERE/"atomic_bindings"


def check_atomic_proof(a):
    plan = json.loads((ATOMIC/"proof.json").read_bytes())
    model = policy.inputs(a.packet,a.arm)[0]
    text = policy.source(a.packet)[1]
    sail = text[text.index("function MemAtomic ("):text.index("val IsD128Enabled :")].encode()
    c = b"\n".join(model.splitlines()[267649:268125])
    result = proof.run_checker("reconciliation/atomic_bindings",[],
                               [sail,c,(ATOMIC/"Cases.lean.in").read_bytes()])
    table,source = result.split(b"\n",1)
    operations = json.loads(table)
    files = {k:(HERE/(k+".lean")).read_text() for k in plan["modules"]}
    files["ClosureAtomicCases"] = source.decode()
    files["ClosureAtomic"] = (HERE/"ClosureAtomic.lean").read_text()
    info = dict(model=policy.MODEL,sail=digest(sail),generated=digest(c),
                cases=len(operations["c"]),sourceMutations=4)
    proof.seal(a,plan["report"],files,{"operations":operations},info,plan["imports"],plan["controls"])


ATOMIC_REPORT = "8a317d898a5abe97fda78fac47930441ed44e797c4cf72766379c3bc5f121505"


def atomic_driver(direct):
    invoke = (HERE/"atomic_trials/Invoke.c.in").read_bytes()
    return proof.run_checker("reconciliation/atomic_trials",["driver"],[direct,invoke])


def atomic_corpus():
    cases,requests = proof.run_checker("reconciliation/atomic_trials",["corpus"],[]).splitlines(keepends=True)
    full,schedule,image = json.loads(requests)
    return cases,full,schedule,dict(image)


def atomic_assemble(driver,keys,source,cases,full,schedule,image,seeds,bank,raw_sha,log,verdicts,traffic):
    actual,ordered,changes = expand(seeds,bank,keys,full,schedule)
    check(actual==raw_sha and ordered==["ok"]*528,"incomplete or failed atomic endpoints")
    prediction = proof.run_checker("reconciliation/atomic_trials",["predict"],[source.encode(),seeds])
    metadata,events,expected = prediction.split(b"\n",2)
    check(expected==bank,"independent atomic result")
    slots,counts = json.loads(metadata)
    stats,rows,wire = memory(log,schedule,image,atomic=True)
    check(rows==events+b"\n" and wire==traffic,"atomic RAM mismatch")
    totals = json.loads(proof.run_checker("reconciliation/atomic_trials",["verdicts"],[verdicts]))
    files = {"bank.txt":bank,"native.txt":log,"sail.txt":traffic,"verdicts.txt":verdicts,
             "cases.json":cases,"image.txt":image_bytes(image)}
    report = dict(model=policy.MODEL,object=policy.OBJECT,driver=digest(driver),target=digest(plugin()),
                  execution=REPORT,seeds=digest(seeds),inputs=digest(encode(full,image,schedule)),
                  native=actual,files={k:digest(v) for k,v in files.items()},patterns=slots,counts=counts,
                  changes=changes,ram=stats,comparisons=len(full)*len(keys),interpreter=totals)
    files["report.json"] = serialized(report)
    return files


def main():
    p = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    stage = p.add_mutually_exclusive_group()
    stage.add_argument("--run-storage",action="store_true",help="check sparse byte and tag storage")
    stage.add_argument("--run-atomic-proof",action="store_true",help="bind eleven atomic operations")
    stage.add_argument("--run-atomic",action="store_true",help="compare atomic decoder trials")
    if "--run-storage" in sys.argv[1:]:
        names = ("packet","arm","build","gmp","execution","lean-bin")
    elif "--run-atomic-proof" in sys.argv[1:]:
        names = ("packet","arm","lean-bin")
    else:
        parent = "execution" if "--run-atomic" in sys.argv[1:] else "concrete"
        names = ("packet","arm","effects",parent,"build","gmp","switch","z3","memo")
    for k in names:
        p.add_argument("--"+k,type=Path,required=k in ("packet","arm","effects","concrete","execution"))
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    a = p.parse_args()
    if a.run_atomic_proof:
        return check_atomic_proof(a)
    if a.run_storage:
        return check_storage(a)
    model,runtime,driver,keys,programs,sigs = generate(a)
    if a.run_atomic:
        driver = atomic_driver(driver)
        source = policy.source(a.packet)[1]
        cases,full,schedule,image = atomic_corpus()
        base = json.loads(read(a.execution/"report.json",1<<20,REPORT))
        original = read(a.execution/"seeds.txt",1<<20,base["files"]["seeds.txt"])
        expected,limit = ATOMIC_REPORT,2<<20
    else:
        full,image,schedule = prepare(a,programs,sigs)
        expected,limit = REPORT,32<<20
    if a.out:
        check(all((a.build,a.gmp,a.switch,a.z3)),"supply --build --gmp --switch and --z3")
        with TemporaryDirectory() as tmp:
            work = Path(tmp).resolve()
            plain,log = native(work,a,model,runtime,driver,encode(full,image,schedule))
            raw_sha = digest(plain)
            seeds,bank = reduce_bank(plain,keys,full,schedule)
            del plain
            if a.run_atomic:
                check(seeds==original,"initial register mismatch")
            print("Native links agree. Running Sail.",flush=True)
            requests = bank if a.run_atomic else controls(seeds,bank)[0]
            verdicts,traffic = sail_run(a,work,seeds,requests,image_bytes(image))
    else:
        manifest = json.loads(read(a.archive/"report.json",1<<20,expected))
        raw_sha = manifest["native"]
        def pinned(k):
            return read(a.archive/k,limit,manifest["files"][k])
        seeds = original if a.run_atomic else pinned("seeds.txt")
        bank,log,verdicts,traffic = map(pinned,("bank.txt","native.txt","verdicts.txt","sail.txt"))
    if a.run_atomic:
        result = atomic_assemble(driver,keys,source,cases,full,schedule,image,seeds,bank,raw_sha,log,verdicts,traffic)
    else:
        result = assemble(driver,runtime,keys,full,image,schedule,seeds,bank,raw_sha,log,verdicts,traffic)
    measured = digest(result["report.json"])
    print("528 atomic decode and execution cases" if a.run_atomic else "Report",measured,flush=True)
    check(measured==expected,"different comparison report")
    if a.out:
        a.out.mkdir(parents=True,exist_ok=False)
        for k,v in result.items():
            (a.out/k).write_bytes(v)
    else:
        check(set(p.name for p in a.archive.iterdir())==result.keys(),"archive inventory")
        for k,v in result.items():
            check(read(a.archive/k,limit)==v,"changed "+k)


if __name__=="__main__":
    main()
