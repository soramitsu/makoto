"""Independent full-bank and ordered byte-memory comparison on direct Sail/C sequences."""
import argparse
from collections import Counter
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import closure_state as state
import operand_proofs as proof
from closure_state import check,read,digest,initial,replay,policy
from concrete_replay import regen,serialized

REPORT = "0bcadc7377ef5e99b2a23378bee2ac8a02a3a767d8f4cb17ff07084a77218f60"


def controls(seeds,bank):
    lines = bank.splitlines()
    bad = []
    reasons = []
    def change(ordinal,old,new,reason):
        raw = lines[ordinal].split(b" ",1)[1]
        check(raw.count(old)==1 and old!=new,"control location")
        bad.append(str(len(lines)+len(bad)).encode()+b" "+raw.replace(old,new)+b"\n")
        reasons.append(reason)
    change(0,b"b2048:e101221 ",b"b2048:e101220 ","different _Z")
    change(0,b" end -1 ",b" end 1 ","terminal ok vs Error_ExceptionTaken")
    change(0,b"i32 i2 i1 ",b"i32 i2 i2 ","different _Z")
    change(0,b" .",b" reg __ExclusiveMonitorSet t .","different __ExclusiveMonitorSet")
    for key,old,new in [(b"SPERecordData",b"v64 b8:0",b"v64 b8:1"),(b"TSTATE",b"A b1:0",b"A b1:1")]:
        value = seeds.splitlines()[0].split(b" reg "+key+b" ")[1].split(b" reg ")[0]
        check(old in value,"missing negative input")
        change(0,b" .",b" reg "+key+b" "+value.replace(old,new,1)+b" .","different "+key.decode())
    change(5147,b" 1 execute_",b" 0 execute_","different _Z")
    change(5147,b" 1 execute_",b" 2 execute_","missing predecessor")
    return bank+b"".join(bad),reasons


def sail_run(a,work,seeds,bank,image):
    root = work/"arm-v9.4-a"
    root.mkdir()
    arm = regen.arm_info(a.packet/"inputs/new/arm-v9.4-a", "new", root)
    regen.stage_library(a.packet/"inputs/releases/sail-0.19.tbz",work/"lib")
    check(not any((p/"sail_config.json").exists() for p in (root,*root.parents)),"implicit config")
    files = {"compare.ml":state.plugin(),"bank":bank,"seeds.txt":seeds,"image":image}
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
    """Reconstruct every native output byte, including all unchanged registers."""
    images = {}
    rows = iter(seeds.splitlines(keepends=True))
    for mode in initial.MODES:
        h,values = state.snapshot(next(rows),keys)
        check(h==str(mode).encode() and [v.split(b" ",1)[0].decode() for v in values]==keys,"seed")
        images[mode] = values
    check(next(rows,None) is None,"extra seed")
    slots = {k.encode():i for i,k in enumerate(keys)}
    check(len(keys)==len(slots)==1391,"register slots")
    proof = sha256(seeds)
    changes = Counter()
    ordered = []
    rows = iter(bank.splitlines(keepends=True))
    for chain in schedule:
        for phase,i in enumerate(chain):
            mode,_,entry = full[i]
            line = next(rows)
            check(line.endswith(b" .\n"),"partial endpoint")
            header,*delta = line[:-3].split(b" reg ")
            name,tag = header.decode().split(" end ")
            check(name==f"{len(ordered)} {mode} {phase} {entry}" and tag in replay.OUTCOMES and
                  (phase+1==len(chain) or tag=="-1"),"wrong entry or outcome")
            ordered.append(replay.OUTCOMES[tag])
            values = images[mode].copy()
            last = -1
            for v in delta:
                k = v.split(b" ",1)[0]
                index = slots[k]
                check(index>last and v!=values[index],"uncanonical register change")
                changes[k.decode()] += 1
                values[index] = v
                last = index
            proof.update(header+b" reg "+b" reg ".join(values)+b" .\n")
    check(next(rows,None) is None,"trailing endpoint")
    return proof.hexdigest(),ordered,dict(changes)


def gather(log,count):
    rows = [[] for _ in range(count)]
    last = 0
    for line in log.decode("ascii").splitlines():
        n,k,p,v = line.split()
        n,p,v = int(n),int(p),int(v)
        check(last<=n<count and k in ("R","W") and 0<=p<2**64 and 0<=v<=255,"invalid byte access")
        rows[n].append((k,p,v))
        last = n
    return rows


def coherent(rows,schedule,image):
    stats = Counter()
    index = 0
    for chain in schedule:
        written = {}
        carried = False
        for phase,_ in enumerate(chain):
            for op,p,v in rows[index]:
                stats[op] += 1
                if op=="W":
                    written[p] = (phase,v)
                    continue
                writer,value = written.get(p,(-1,image.get(p,0)))
                check(op=="R" and v==value,"stale read")
                stats["nonzero"] += int(v!=0)
                if 0<=writer<phase:
                    stats["forwarded"] += 1
                    if image.get(p,0)!=v:
                        stats["changed"] += 1
                        carried = True
            index += 1
        if len(chain)>1:
            check(carried,"pair did not observe a changed byte")
            stats["observing_pairs"] += 1
    check(index==len(rows),"wrong number of RAM rows")
    return dict(stats)


def assemble(driver,runtime,keys,full,image,schedule,seeds,bank,raw_sha,log,verdicts,traffic):
    actual,ordered,changes = expand(seeds,bank,keys,full,schedule)
    check(actual==raw_sha,"incomplete state recovery")
    requests,reasons = controls(seeds,bank)
    totals = Counter()
    for i,(expected,row) in enumerate(zip(ordered+reasons,verdicts.decode().splitlines(),strict=True)):
        ordinal,steps,calls,reads,writes,result = row.split(" ",5)
        check(ordinal==str(i) and int(steps)>=0,"Sail result order")
        if i<len(ordered):
            check(result==expected and int(steps)>0,"Sail comparison "+row)
            totals.update(dict(steps=int(steps),calls=int(calls),reads=int(reads),writes=int(writes)))
        else:
            check(result.startswith("FAILED ") and result.endswith('Failure("'+expected+'")'),
                  "control failed for wrong reason "+row)
    rows = gather(log,len(ordered))
    data = replay.ram_serialize(rows)
    independent = traffic.splitlines(keepends=True)
    check(len(independent)==len(ordered)+len(reasons) and
          b"".join(independent[:len(ordered)])==data,"external RAM disagreement")
    counts = coherent(rows,schedule,image)
    # Check a stale read after a store and an omitted initial image separately
    # from the byte-for-byte comparison against the Sail log.
    for attempt in ("initial","continuation"):
        try:
            if attempt=="initial":
                coherent(rows,schedule,{})
            else:
                coherent(rows,[(i,) for chain in schedule for i in chain],image)
        except ValueError as e:
            check(str(e)=="stale read","unrelated control failure")
        else:
            raise ValueError("missed RAM control")
    files = {"seeds.txt":seeds,"bank.txt":bank,"image.txt":state.image_bytes(image),
             "verdicts.txt":verdicts,"native.txt":log,"sail.txt":traffic,"memory.txt":data,
             "registers.json":serialized(keys),"programs.json":serialized(schedule)}
    report = dict(model=policy.MODEL,object=policy.OBJECT,driver=digest(driver),target=digest(state.plugin()),
                  observed=digest(state.instrument(runtime["rts.c"])),entries=digest(requests),
                  inputs=digest(state.encode(full,image,schedule)),native=actual,
                  files={k:digest(v) for k,v in files.items()},controls=reasons,programs=len(schedule),
                  outcomes=dict(Counter(ordered)),ram=counts,registers=len(keys),changes=changes,
                  initial_bytes=len(image),comparisons=len(ordered)*len(keys),interpreter=dict(totals))
    print(len(ordered),"executions",report["comparisons"],"register comparisons",counts,flush=True)
    files["report.json"] = serialized(report)
    return files


STORAGE = state.HERE/"storage_trials"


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
    driver = (state.HERE/"closure_storage.c").read_bytes()
    inputs,reference = storage_samples()
    measured = storage_native(a,driver,inputs)
    check(measured==reference,"RAM and tag probe")
    bad = {k:proof.run_checker("reconciliation/storage_trials",[k],[data]) for k in plan["edits"]}
    check(len(set([data,*bad.values()]))==8,"redundant control")
    files = {k:(state.HERE/(k+".lean")).read_text() for k in plan["modules"]}
    runner = (state.HERE/"ClosureRunner.lean").read_bytes()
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


ATOMIC = state.HERE/"atomic_bindings"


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
    files = {k:(state.HERE/(k+".lean")).read_text() for k in plan["modules"]}
    files["ClosureAtomicCases"] = source.decode()
    files["ClosureAtomic"] = (state.HERE/"ClosureAtomic.lean").read_text()
    info = dict(model=policy.MODEL,sail=digest(sail),generated=digest(c),
                cases=len(operations["c"]),sourceMutations=4)
    proof.seal(a,plan["report"],files,{"operations":operations},info,plan["imports"],plan["controls"])


ATOMIC_REPORT = "8a317d898a5abe97fda78fac47930441ed44e797c4cf72766379c3bc5f121505"


def atomic_driver(direct):
    invoke = (state.HERE/"atomic_trials/Invoke.c.in").read_bytes()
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
    rows = gather(log,len(full))
    check(serialized(rows)==events+b"\n" and replay.ram_serialize(rows)==traffic,"atomic RAM mismatch")
    stats = coherent(rows,schedule,image)
    totals = json.loads(proof.run_checker("reconciliation/atomic_trials",["verdicts"],[verdicts]))
    files = {"bank.txt":bank,"native.txt":log,"sail.txt":traffic,"verdicts.txt":verdicts,
             "cases.json":cases,"image.txt":state.image_bytes(image)}
    report = dict(model=policy.MODEL,object=policy.OBJECT,driver=digest(driver),target=digest(state.plugin()),
                  execution=REPORT,seeds=digest(seeds),inputs=digest(state.encode(full,image,schedule)),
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
    model,runtime,driver,keys,programs,sigs = state.generate(a)
    if a.run_atomic:
        driver = atomic_driver(driver)
        source = policy.source(a.packet)[1]
        cases,full,schedule,image = atomic_corpus()
        base = json.loads(read(a.execution/"report.json",1<<20,REPORT))
        original = read(a.execution/"seeds.txt",1<<20,base["files"]["seeds.txt"])
        expected,limit = ATOMIC_REPORT,2<<20
    else:
        full,_,image,schedule = state.prepare(a,programs,sigs)
        expected,limit = REPORT,32<<20
    if a.out:
        check(all((a.build,a.gmp,a.switch,a.z3)),"supply --build --gmp --switch and --z3")
        with TemporaryDirectory() as tmp:
            work = Path(tmp).resolve()
            plain,log = state.native(work,a,model,runtime,driver,state.encode(full,image,schedule))
            raw_sha = digest(plain)
            seeds,bank = state.reduce_bank(plain,keys,full,schedule)
            del plain
            if a.run_atomic:
                check(seeds==original,"initial register mismatch")
            print("Native links agree. Running Sail.",flush=True)
            requests = bank if a.run_atomic else controls(seeds,bank)[0]
            verdicts,traffic = sail_run(a,work,seeds,requests,state.image_bytes(image))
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
