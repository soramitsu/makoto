"""Clang, Sail and Lean bindings for the native concrete replay drivers."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

import operand_proofs as proof
from integrated_build import Policy as policy
import regenerated_tokens as regen
from operand_proofs import check, read, serialized, digest, run_checker

HERE = Path(__file__).resolve().parent
ABI = "reconciliation/concrete_abi"
INITIAL = "reconciliation/initial_bank"
MODES = json.loads((HERE/"initial_bank/modes.json").read_bytes())
PRIOR = "6884375d44a0f2890bae04affa45d31a18135c34870170f85c7127ba31560c36"
PROGRAMS = "95f2528c87763a910a3fb76a1e8454ae492035e16355665ef9de5b74bc87ddfc"
FORMALS = "f3f52f06500eb168b6cc2e31ec5df6b671e513f16dbfb575c6c8eca1dea4f4ea"
MEMO = "8df4081ba96376c43134b114a7921c502ab3679dba95550098e83a8564c0c7af"
REPORT = "536f2bd351763b9fe0d3bee488bdbf6f082b178dbe05496a0ff1d83007c348bc"
SUPPLEMENT = "51ad63a35145c56f4ffa1b0dfc6ae71a5a62d012a94355035d894b5c182b9fb3"
OUTCOMES = {"-1":"ok","1":"Error_ExceptionTaken","6":"Error_Undefined","7":"Error_Unpredictable"}


def plugin():
    return regen._reader("concrete_events","plugin",HERE/"concrete_sail.ml",HERE/"concrete_bank.ml")


def sail_workspace(packet,work,switch,z3):
    root = work/"arm-v9.4-a"
    root.mkdir()
    arm = regen.arm_info(packet/"inputs/new/arm-v9.4-a", "new", root)
    regen.stage_library(packet/"inputs/releases/sail-0.19.tbz",work/"lib")
    (work/"z3").symlink_to(z3.resolve(strict=True))
    switch = switch.resolve(strict=True)
    env = dict(os.environ,SAIL_DIR=str(work),SAIL_PLUGIN_DIR=str(switch/"share/libsail/plugins"),
               PATH=os.pathsep.join([str(work),str(switch/"bin"),os.environ["PATH"]]),LC_ALL="C")
    return root,arm,env


def sail_run(packet,work,switch,z3,memo,helpers,requests,seeds,bank):
    root,arm,env = sail_workspace(packet,work,switch,z3)
    check(not any((p/"sail_config.json").exists() for p in (root,*root.parents)),"implicit config")
    (root/"concrete_sail.ml").write_bytes(plugin())
    (root/"bank").write_bytes(bank)
    (root/"seeds.txt").write_bytes(seeds)
    (root/"helpers").write_bytes(helpers)
    (root/"events").write_bytes(requests)
    if memo:
        (root/"z3_problems").write_bytes(read(memo,8<<20,MEMO))
    args = ["ocamlfind","ocamlopt","-package","libsail","-shared","-o","compare.cmxs","concrete_sail.ml"]
    subprocess.run(args,cwd=root,env=env,check=True)
    inputs = regen.arguments(arm)[8:-2]
    cmd = ["sail","--plugin","./compare.cmxs","-memo_z3","-concrete",*inputs]
    version = subprocess.check_output(["sail","-version"],cwd=root,env=env)
    check(version.startswith(b"Sail 0.19.0"),"unexpected Sail version")
    with (work/"sail.log").open("wb") as out:
        result = subprocess.run(cmd,cwd=root,env=env,stdout=out,stderr=subprocess.STDOUT)
    check(result.returncode==0,"Sail failed\n"+(work/"sail.log").read_text()[-1600:])
    return tuple(read(root/k,8<<20) for k in ("verdicts","independent","traffic"))


def trace_driver(mode,model,source,programs,sigs):
    rows = [[k,sigs[k],p] for k,p in programs.items()]
    return run_checker(ABI,[mode],[model,source.encode(),serialized(rows),
                                 (HERE/"concrete_trace.c").read_bytes()])


def bank_schema(types,source):
    return run_checker(ABI,["bank-schema"],[types,source.encode()])


def bank_driver(raw,types,source):
    projection = bank_schema(types,source)
    data = run_checker(INITIAL,["driver"],[
        raw,types,source.encode(),projection,serialized(MODES)])
    selected,driver = data.split(b"\n",1)
    return driver,json.loads(selected)


def requests_for(stage,keys,sigs,programs):
    rows = [[k,sigs[k],programs[k]] for k in keys]
    records = run_checker(ABI,[stage],[serialized(rows)])
    check(len(records)==len(keys)*4*35*8,"wrong direct ABI request count")
    return records


def generate(a,work=None):
    model,runtime,_,_ = policy.inputs(a.packet,a.arm)
    if work is None:
        table = read(a.joint/"targets.csv",2<<20,PRIOR)
        keys = json.loads(run_checker("reconciliation/concrete_events",["select"],[table]))
    else:
        keys = json.loads(read(work/"keys.json",2<<20))
    programs = json.loads(read(a.effects/"values/targets.json",64<<20,PROGRAMS))
    sigs = json.loads(read(a.arm/"compiler/execution-formals/signatures.json",32<<20,FORMALS))
    programs = {k:programs[k] for k in keys}
    sigs = {k:sigs[k] for k in keys}
    _,src = policy.source(a.packet)
    raw = trace_driver("direct",model,src,programs,sigs)
    helpers,probes = trace_driver("observer",model,src,programs,sigs).split(b"\0",1)
    check(len(helpers.splitlines())==432,"helper inventory")
    requests = requests_for("projection",keys,sigs,programs)
    return model,runtime,raw,probes,helpers,requests,keys


def native(a,work,model,runtime,raw,probes,requests,seed_driver):
    obj = policy.verify_folder(a.build,model,runtime)
    gmp = a.gmp.resolve()
    direct = policy.build.link(work,gmp,raw,obj,runtime,policy=True)
    (work/"merged.c").write_bytes(model+probes)
    cc = ["/usr/bin/clang","-I",gmp/"include","-DHAVE_SETCONFIG","-O0"]
    subprocess.run([*cc,"-w","-Dmain=armv9main","-c","merged.c"],cwd=work,check=True)
    subprocess.run([*cc,"-Wl,-reproducible",*policy.build.SOURCES,"merged.o","-L",gmp/"lib",
                    "-lgmp","-lz","-o","recorder"],cwd=work,check=True)

    def launch(binary,filename):
        run = subprocess.run([binary,filename],cwd=work,input=requests,capture_output=True,timeout=900)
        check(run.returncode==0 and not run.stderr and not run.stdout,"model diagnostics "+
              str((run.returncode,run.stderr[:500],run.stdout[:500])))
        return read(work/filename,64<<20)
    plain,pairs = launch(direct,"plain"),launch(work/"recorder","pairs")
    (work/"seeds").mkdir()
    seed = policy.build.link(work/"seeds",gmp,seed_driver,obj,runtime,policy=True)
    run = subprocess.run([seed],capture_output=True,check=True,timeout=30)
    check(not run.stderr,"unexpected initial state diagnostics")
    return plain,pairs,run.stdout


def typed_calls(packet,arm,plain,targets=2090):
    sigs = json.loads(read(arm/"compiler/execution-formals/signatures.json",32<<20,FORMALS))
    sigs = {s["name"]:s for s in sigs.values()}
    src = packet/"inputs/new/arm-v9.4-a"
    info = regen.arm_info(src, "new")
    files = {k:read(src/k,12<<20,h) for k,h in info["inputs"]}
    data = run_checker("reconciliation/typed_calls",["calls"],
                       [serialized([targets,sigs,list(files)]),plain,*files.values()])
    header,code = data.split(b"\n",1)
    return code,json.loads(header)


def typed_variants(source,supplement=False):
    modes = ("supplement",) if supplement else ("vector-length","register","lane","matrix","width")
    files = {"calls.sail":source}
    for mode in modes:
        name = "vector-length" if supplement else mode
        files[name+".sail"] = run_checker("reconciliation/typed_calls",[mode],[source])
    return files


def check_types(packet,switch,z3,variants):
    with TemporaryDirectory() as tmp:
        root,_,env = sail_workspace(packet,Path(tmp),switch,z3)
        version = subprocess.check_output(["sail","-version"],cwd=root,env=env)
        check(version.startswith(b"Sail 0.19.0"),"Sail version")
        failures = {}
        for filename,data in variants.items():
            (root/filename).write_bytes(data)
            cmd = ["sail","--just-check","--no-warn","src/prelude.sail",filename]
            output = subprocess.run(cmd,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            msg = re.sub(r"\x1b\[[0-9;]+m","",output.stdout.decode())
            if filename=="calls.sail":
                check(output.returncode==0,"positive trial\n"+msg[-700:])
            else:
                check(output.returncode!=0,"accepted "+filename)
                failures[filename] = int(run_checker("reconciliation/typed_calls",["diagnostic"],
                    [filename.encode(),variants["calls.sail"],data,msg.encode()]))
        return failures


def observe_arguments(a,work):
    plain = read(work/"direct.log",64<<20)
    source,summary = typed_calls(a.packet,a.arm,plain)
    variants = typed_variants(source)
    for name,body in variants.items():
        (work/"variants"/name).write_bytes(body)
    (work/"abi.json").write_bytes(serialized(summary))
    if a.out:
        rejected = check_types(a.packet,a.switch,a.z3,variants)
        (work/"rejected.json").write_bytes(serialized(rejected))


RAM = proof.HERE/"ram_trials"


def ram_instrument(rts):
    check(digest(rts)==policy.build.RUNTIME["rts.c"],"RAM source")
    return run_checker("reconciliation/ram_trials",["instrument"],[rts,(RAM/"Observer.c.in").read_bytes()])



def ram_validate(data,targets=2090):
    n,counts = json.loads(run_checker("reconciliation/ram_trials",["validate"],[data]))
    check(n==targets*2,"RAM trace population")
    return counts


def ram_gather(inputs,plain,raw,targets=2090):
    return run_checker("reconciliation/ram_trials",["gather"],[inputs,plain,raw,str(targets).encode()])


def ram_capture(work,a,model,runtime,driver,inputs,plain,targets=2090):
    """Link the unmodified policy object and driver, observing only rts.c RAM."""
    check(digest(model)==policy.MODEL and
          {k:digest(v) for k,v in runtime.items()}==policy.build.RUNTIME,"wrong RAM model")
    obj = policy.verify_folder(a.build,model,runtime)
    check(driver.count(b'out("%d %lld ",target,input[2]);\n        if(fflush(stream)) return 13;')==1,
          "unrecognized child boundary")
    with TemporaryDirectory(dir=work) as temp:
        root = Path(temp)
        for k,v in runtime.items():
            (root/k).write_bytes(ram_instrument(v) if k=="rts.c" else v)
        (root/"trial.c").write_bytes(driver)
        (root/"armv9.o").write_bytes(obj)
        gmp = a.gmp.resolve()
        subprocess.run(["/usr/bin/clang","-Wl,-reproducible","-O0","-DHAVE_SETCONFIG",
                        "-I",gmp/"include","trial.c",*policy.build.SOURCES,"armv9.o",
                        "-L",gmp/"lib","-lgmp","-lz","-o","trial"],cwd=root,check=True)
        run = subprocess.run(["./trial","memory.log"],cwd=root,input=inputs,capture_output=True,
                             timeout=900,check=True)
        check(not run.stderr,"RAM diagnostics "+repr(run.stderr[:200]))
        check(read(root/"memory.log",64<<20)==plain,"RAM observer changed endpoint")
        return ram_gather(inputs,plain,run.stdout,targets)


def direct_inputs(a,work):
    """Render a C driver for the already checked complementary target table."""
    model,runtime,_,_ = policy.inputs(a.packet,a.arm)
    keys = json.loads(read(work/"keys.json",1<<20))
    sigs = json.loads(read(a.arm/"compiler/execution-formals/signatures.json",32<<20,FORMALS))
    programs = json.loads(read(work/"programs.json",64<<20,PROGRAMS))
    programs = {k:programs.get(k,[]) for k in keys}
    driver = trace_driver("direct-fpsr",model,policy.source(a.packet)[1],programs,sigs)
    requests = requests_for("supplement",keys,sigs,programs)
    return model,runtime,driver,requests


def observe_supplement(work):
    """Host the same Clang, Sail and ABI observers used by the main replay."""
    opts = json.loads(read(work/"options.json",1<<20))
    a = argparse.Namespace(**{k:Path(v) for k,v in opts.items()})
    data = work/"data"
    model,runtime,driver,requests = direct_inputs(a,work)
    (work/"driver.c").write_bytes(driver)
    (data/"cases.bin").write_bytes(requests)
    (work/"plugin.ml").write_bytes(plugin())
    fresh = "out" in opts
    if fresh:
        obj = policy.verify_folder(a.build,model,runtime)
        exe = policy.build.link(work,a.gmp,driver,obj,runtime,policy=True)
        run = subprocess.run([exe,"bank.log"],input=requests,cwd=work,capture_output=True,
                             timeout=600,check=True)
        check(not run.stdout and not run.stderr,"native diagnostics")
        plain = read(work/"bank.log",32<<20)
        log = ram_capture(work,a,model,runtime,driver,requests,plain,483)
        (data/"direct.log").write_bytes(plain)
        (data/"c-memory.txt").write_bytes(log)
    else:
        plain = read(data/"direct.log",32<<20)
        log = read(data/"c-memory.txt",32<<20)
    bank = run_checker(INITIAL,["requests"],[plain,requests])
    (work/"bank").write_bytes(bank)
    if fresh:
        seeds = read(work/"seeds.txt",1<<20)
        empty,verdicts,traffic = sail_run(a.packet,work,a.switch,a.z3,getattr(a,"memo",None),
                                         b"",b"",seeds,bank)
        check(not empty,"unexpected helper replay")
        (data/"independent.txt").write_bytes(verdicts)
        (data/"sail-memory.txt").write_bytes(traffic)
    calls,counts = typed_calls(a.packet,a.arm,plain,483)
    variants = typed_variants(calls,supplement=True)
    counts["rejected"] = (check_types(a.packet,a.switch,a.z3,variants) if fresh else
                          json.loads(read(work/"rejected.json",1<<20)))
    (data/"calls.sail").write_bytes(calls)
    (work/"abi.json").write_bytes(serialized(counts))
    (work/"memory.json").write_bytes(serialized(ram_validate(log,483)))


def ram_executable(a,files,module,runner,inputs,bad):
    if a.archive:
        return read(a.archive/"execution.txt",4096)
    with TemporaryDirectory() as folder:
        root = Path(folder)
        lean = a.lean_bin.resolve()/"lean"
        env = dict(os.environ,LEAN_PATH=folder,LEAN_NUM_THREADS="1")
        def invoke(*args):
            result = subprocess.run([lean,"-j1","-s131072","-DwarningAsError=true",*args],cwd=root,
                                    env=env,capture_output=True,timeout=180)
            check(not result.returncode and not result.stderr,
                  "RAM interpreter "+(result.stdout+result.stderr)[-1500:].decode())
            return result.stdout
        for name,text in files.items():
            (root/(name+".lean")).write_text(text)
            invoke("-o",name+".olean",name+".lean")
        (root/module).write_bytes(runner)
        for name,raw in (inputs|bad).items():
            (root/name).write_bytes(raw)
        return invoke("--run",module,*inputs,*bad)


def check_ram(a):
    check(bool(a.lean_bin)==bool(a.out),"use --lean-bin with --out")
    plan = json.loads((RAM/"proof.json").read_bytes())
    data = read(a.memory,1<<20,plan["memory"])
    generated = run_checker("reconciliation/ram_trials",["proof"],[data,(RAM/"Rows.lean.in").read_bytes()])
    stats,spans,source = generated.split(b"\n",2)
    files = {name:(proof.HERE/(name+".lean")).read_text() for name in plan["files"]}
    files["ConcreteRamRows"] = source.decode()
    runner = (proof.HERE/"ConcreteRamRunner.lean").read_bytes()
    bad = {k:run_checker("reconciliation/ram_trials",[k],[data]) for k in plan["edits"]}
    output = ram_executable(a,files,"ConcreteRamRunner.lean",runner,{"memory.txt":data},bad)
    info = json.loads(run_checker("reconciliation/concrete_events",["ram"],
                                   [data,output,stats,serialized(plan),*bad.values()]))
    print(info["rows"],"rows,",info["spans"],"spans,",json.loads(stats)["counts"],flush=True)
    proof.seal(a,plan["report"],files,{"spans":json.loads(spans)},info,plan["imports"],plan["false"],
               {"ConcreteRamRunner.lean":runner,"execution.txt":output,"memory.txt":data})


def observe(a,work):
    """Bind native-generated cases to Clang, the RAM recorder and Sail."""
    data = work/"data"
    fresh = a.out is not None
    model,runtime,raw,probes,helpers,requests,keys = generate(a,work)
    seed_driver,_ = bank_driver(raw,model[:model.index(b"unit zexecute_")],
                              policy.source(a.packet)[1])
    (work/"direct.c").write_bytes(raw)
    (work/"probes.c").write_bytes(probes)
    (work/"seed.c").write_bytes(seed_driver)
    (work/"observer.c").write_bytes(ram_instrument(runtime["rts.c"]))
    (work/"plugin.ml").write_bytes(plugin())
    (data/"helpers.txt").write_bytes(helpers)
    (data/"cases.bin").write_bytes(requests)
    if fresh:
        plain,pairs,seeds = native(a,work,model,runtime,raw,probes,requests,seed_driver)
        reference = ram_capture(work,a,model,runtime,raw,requests,plain)
        (data/"direct.log").write_bytes(plain)
        (data/"paired.log").write_bytes(pairs)
        (data/"seeds.txt").write_bytes(seeds)
        (data/"c-memory.txt").write_bytes(reference)
    else:
        plain = read(data/"direct.log",64<<20)
        reference = read(data/"c-memory.txt",64<<20)
    bank = run_checker(INITIAL,["suite"],[plain,requests])
    (work/"bank").write_bytes(bank)
    if fresh:
        stream = regen._reader("concrete_events","suite",work/"keys.json",
                               data/"direct.log",data/"paired.log")
        print("All native links agree. Running the Sail interpreter.",flush=True)
        verdicts,independent,traffic = sail_run(a.packet,work,a.switch,a.z3,a.memo,
                                                helpers,stream.split(b"\n",1)[1],seeds,bank)
        (data/"verdicts.txt").write_bytes(verdicts)
        (data/"independent.txt").write_bytes(independent)
        (data/"sail-memory.txt").write_bytes(traffic)
    (work/"memory.json").write_bytes(serialized(ram_validate(reference)))


def capture(work):
    opts = json.loads(read(work/"options.json",1<<20))
    paths = ("archive","out","arm","packet","joint","effects","replay","build","gmp",
             "switch","z3","memo","memory","lean-bin")
    a = argparse.Namespace(**{k.replace("-","_"):Path(opts[k]) if k in opts else None
                              for k in paths})
    if "run-ram" in opts:
        return check_ram(a)
    if "run-arguments" in opts:
        return observe_arguments(a,work)
    return observe(a,work)


if __name__=="__main__":
    if len(sys.argv) == 3 and sys.argv[1] in ("--observe-supplement","--capture"):
        directory = Path(sys.argv[2]).resolve(strict=True)
        if sys.argv[1] == "--observe-supplement":
            observe_supplement(directory)
        else:
            capture(directory)
    else:
        os.environ.setdefault("PYTHON",sys.executable)
        os.execv("/bin/sh",["sh",str(HERE/"concrete_replay.sh"),*sys.argv[1:]])
