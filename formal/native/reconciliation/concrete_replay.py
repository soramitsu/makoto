"""Cross-check dual C executions and the typed Sail interpreter."""
import argparse
from collections import Counter
import csv
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

import operand_proofs as proof
import concrete_trace as trace
import integrated_policy as policy
import regenerated_tokens as regen
from execution_dimensions import abi, check, read
from operand_proofs import serialized, digest, run_checker

HERE = Path(__file__).resolve().parent
PRIOR = "6884375d44a0f2890bae04affa45d31a18135c34870170f85c7127ba31560c36"
PROGRAMS = "95f2528c87763a910a3fb76a1e8454ae492035e16355665ef9de5b74bc87ddfc"
FORMALS = "f3f52f06500eb168b6cc2e31ec5df6b671e513f16dbfb575c6c8eca1dea4f4ea"
MEMO = "8df4081ba96376c43134b114a7921c502ab3679dba95550098e83a8564c0c7af"
REPORT = "536f2bd351763b9fe0d3bee488bdbf6f082b178dbe05496a0ff1d83007c348bc"
OUTCOMES = {"-1":"ok","1":"Error_ExceptionTaken","6":"Error_Undefined","7":"Error_Unpredictable"}


def controls(events):
    """Change one requested operand or action in each first run."""
    bad = []
    kinds = Counter()
    for row in events[:2090]:
        match = re.search(r" call \w+ \d+ (i-?\d+|b\d+:[0-9a-f]+|t|f) ",row)
        if match:
            token = match[1]
            if token[0]=="i":
                changed = "i"+str(int(token[1:])+1)
            elif token[0]=="b":
                prefix,value = token.split(":")
                changed = prefix+":"+format(int(value,16)^1,"x")
            else:
                changed = {"t":"f","f":"t"}[token]
            bad.append(row[:match.start(1)]+changed+row[match.end(1):])
            kinds["operand"] += 1
        elif " call " in row:
            bad.append(row.replace(" call "," call wrong_",1))
            kinds["name"] += 1
        else:
            bad.append(re.sub(r" end (-?\d+) ",lambda m:" end "+("1" if m[1]=="-1" else "-1")+" ",row))
            kinds["outcome"] += 1
        check(bad[-1]!=row,"ineffective control")
    row = events[0]
    bad += [row.replace("b128:304050607080911","b128:304050607080910",1),
            row.replace(" call CheckSVEEnabled 1 u u . .","",1),
            row.replace(" call CheckSVEEnabled 1 u u . ."," call CheckSVEEnabled 1 u u . ."*2,1),
            row+" ."]
    fault = next(r for r in events if " fault 1 " in r)
    bad.append(fault.replace(" fault 1 "," fault 6 ",1))
    register = next(r for r in events if " end -1 reg PSTATE " in r)
    start,last = register.split(" end -1 ")
    bad.append(start+" end -1 "+re.sub(r" C b1:([01]) ",lambda m:f" C b1:{1-int(m[1])} ",last))
    bad.append(row.replace("call AddWithCarry 3 b32:","call AddWithCarry 3 b33:",1))
    kinds["width"] += 1
    kinds.update(["reply","missing","duplicate","trailing","helper_exception","final_register"])
    return bad,dict(kinds)


def suite(events):
    bad,kinds = controls(events)
    data = "".join(f"{i} {row}\n" for i,row in enumerate(events+bad))
    return data.encode(),kinds


def plugin():
    code = (HERE/"concrete_sail.ml").read_text()
    bank = (HERE/"concrete_bank.ml").read_text()
    check(code.count("let driver _")==1 and code.count("  execute state\n")==1,"plugin entry")
    return code.replace("let driver _",bank+"\nlet driver _").replace(
        "  execute state\n","  execute_bank state;\n  execute state\n").encode()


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


def requests_for(stage,keys,sigs,programs):
    rows = [[k,sigs[k],programs[k]] for k in keys]
    records = run_checker("reconciliation/concrete_abi",[stage],[serialized(rows)])
    check(len(records)==len(keys)*4*35*8,"wrong direct ABI request count")
    return records


def generate(a):
    model,runtime,_,_ = policy.inputs(a.packet,a.arm)
    rows = list(csv.DictReader(io.StringIO(read(a.joint/"targets.csv",2<<20,PRIOR).decode())))
    selected = [r for r in rows if r["family_packet"]=="projection only"]
    keys = sorted(r["generated_c_function"] for r in selected)
    check(len(set(keys))==len(keys)==2090 and
          sum(int(r["call_sites"]) for r in selected)==8802 and
          sum(int(r["c_positions"]) for r in selected)==60643,"target set")
    programs = json.loads(read(a.effects/"values/targets.json",64<<20,PROGRAMS))
    sigs = json.loads(read(a.arm/"compiler/execution-formals/signatures.json",32<<20,FORMALS))
    programs = {k:programs[k] for k in keys}
    sigs = {k:sigs[k] for k in keys}
    helper_set = {e[2] for p in programs.values() for e in trace.walk(p)
                  if e[0]=="call"}-{"assert","zError_Undefined","zError_Unpredictable"}
    helpers = "".join(k+"\n" for k in sorted(map(trace.name,helper_set))).encode()
    check(len(helper_set)==432,"helper inventory")
    indexes = abi.census.index(model)
    bodies = {k:model[indexes[k]].decode() for k in keys}
    headers = {k:model[indexes[k]].splitlines()[0].decode() for k in sorted(helper_set)}
    types = model[:model.index(b"unit zexecute_")].decode()
    _,src = policy.source(a.packet)
    raw = trace.direct(trace.Schema(types,src),programs,sigs,bodies,types)
    probes = trace.observer(trace.Schema(types,src),programs,sigs,headers,bodies)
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


def extract(keys,plain,pairs):
    original = plain.decode("ascii").splitlines()
    dual = pairs.decode("ascii").splitlines()
    check(len(original)==len(dual)==4*len(keys),"incomplete corpus")
    events = []
    for i,key in enumerate(keys*2):
        for j in (0,1):
            label = f"{i%len(keys)} {j} {trace.name(key)} "
            line = original[2*i+j]
            check(line.startswith(label) and line.endswith(" status 0"),"original process "+label)
            check(line[len(label):]==original[2*i][len(label):],"unstable original "+label)
        before,after = dual[2*i:2*i+2]
        check(before==original[2*i] and after.startswith(label),"original link drift "+label)
        entry,terminal = before.split(" end ")
        trace_body,observed = after.split(" end ")
        check(terminal==observed and
              trace_body.startswith(entry.replace(" 0 execute_"," 1 execute_",1)),
              "changed endpoint "+label)
        body,bank = after.split(" bank ")
        check(len(bank.split())>100,"truncated bank")
        events.append(body.split(" ",2)[2])
    return events


def results(keys,helpers,events,controls_by_kind,verdicts):
    lines = verdicts.decode().splitlines()
    check(len(lines)==len(events)+sum(controls_by_kind.values()),"missing verdict")
    totals = Counter()
    outcomes = Counter()
    touched = Counter()
    inventory = []
    for i,line in enumerate(lines):
        fields = line.split()
        check(int(fields[0])==i,"out of order verdict")
        if i>=len(events):
            check(fields[5]=="FAILED" and 'Failure("' in line and
                  any(t in line for t in (" got ","expected ","terminal ","trailing events")),
                  "wrong control rejection "+line[:120])
            continue
        row = events[i]
        name = keys[i%len(keys)]
        outcome = OUTCOMES[row.split(" end ")[1].split()[0]]
        calls = re.findall(r" call (\w+) ",row)
        fault = re.findall(r" fault (\d+) ",row)
        check(len(fault)<=1 and (not fault or OUTCOMES[fault[0]]==outcome),"helper fault")
        check(len(fields)==7 and fields[5:]==[outcome,calls[-1] if fault else "-"] and
              int(fields[2])==len(calls) and int(fields[1])>0,"Sail "+line[:200])
        touched.update(calls)
        outcomes[outcome] += 1
        nums = list(map(int,fields[1:5]))
        totals.update(dict(zip(("steps","calls","reads","writes"),nums,strict=True)))
        inventory.append([name,i//len(keys),*nums,outcome,fields[-1]])
    allowed = set(helpers.decode().splitlines())
    check(touched.keys()<=allowed,"unexpected helper")
    stats = dict(targets=len(keys),cases=len(events),totals=dict(totals),outcomes=dict(outcomes),
                 helper_calls=dict(touched),untouched=sorted(allowed-touched.keys()),
                 controls=controls_by_kind,observed_helpers=len(touched),
                 original_executions=2*len(events),helper_faults=sum(" fault " in e for e in events))
    return stats,inventory


def endpoint(keys,events,seeds,actual,traffic,reference):
    modes = {}
    for row in seeds.decode().splitlines():
        mode = int(row.split()[0])
        check(mode not in modes and row.endswith(".") and row.count(" reg ")==1329,
              "invalid initial image")
        modes[mode] = digest(row.encode())
    check(list(modes)==trace.MODES,"wrong initial modes")
    lines = actual.decode().splitlines()
    bad = ["different R0","different _Z","terminal ok vs Error_ExceptionTaken",
           "different _Z","different _PC","different FPSR"]
    check(len(lines)==len(events)+len(bad),"missing independent outcomes")
    counts = Counter()
    clean = set()
    profiles = Counter()
    for i,line in enumerate(lines):
        if i>=len(events):
            check(line.startswith(str(i)+" ") and
                  line.endswith(' FAILED outcome Failure("'+bad[i-len(events)]+'")'),
                  "wrong or missing independent rejection "+line[:160])
            continue
        outcome = OUTCOMES[events[i].split(" end ")[1].split()[0]]
        p = line.split()
        check(len(p)==6 and int(p[0])==i and p[5]==outcome and int(p[1])>0,
              "independent execution "+line[:230])
        counts.update(dict(zip(("steps","calls","reads","writes"),map(int,p[1:5]),strict=True)))
        profiles[outcome] += 1
        if outcome=="ok":
            clean.add(keys[i%len(keys)])
    mem = ram_validate(reference)
    check(traffic==reference+"".join(f"{i} 0\n" for i in range(4180,4186)).encode(),
          "Sail memory observations do not reproduce the full C log")
    return dict(counts=dict(counts),initial=modes,memory=mem,outcomes=dict(profiles),
                normal_targets=len(clean),exception_only=sorted(set(keys)-clean),controls=bad)


def assemble(keys,raw,probes,helpers,requests,plain,pairs,verdicts,seed_driver,
             seeds,independent,traffic,reference,runtime):
    events = extract(keys,plain,pairs)
    sail,kinds = suite(events)
    stats,inventory = results(keys,helpers,events,kinds,verdicts)
    stats["independent"] = endpoint(keys,events,seeds,independent,traffic,reference)
    data = {"cases.bin":requests,"helpers.txt":helpers,"events.txt":sail,
            "direct.log":plain,"paired.log":pairs,"verdicts.txt":verdicts,
            "seeds.txt":seeds,"independent.txt":independent,"sail-memory.txt":traffic,
            "c-memory.txt":reference,"inventory.json":serialized(inventory)}
    stats.update(model=policy.MODEL,object=policy.OBJECT,direct=digest(raw),instrumentation=digest(probes),
                 sail_target=digest(plugin()),seed_driver=digest(seed_driver),
                 memory_observer=digest(ram_instrument(runtime["rts.c"])),
                 bank_suite=digest(trace.bank_requests(plain,requests,controls=True)),
                 files={k:digest(v) for k,v in data.items()})
    data["report.json"] = serialized(stats)
    return data


ARGUMENT_REPORT = "07ad867a4c559e89a376856be39f463bd343cbaf4be0eee54278aa5daa1d58df"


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


def check_arguments(a):
    m = json.loads(read(a.replay/"report.json",1<<20,REPORT))
    plain = read(a.replay/"direct.log",64<<20,m["files"]["direct.log"])
    source,summary = typed_calls(a.packet,a.arm,plain)
    variants = typed_variants(source)
    if a.out:
        check(a.switch and a.z3,"supply --switch and --z3")
        failures = check_types(a.packet,a.switch,a.z3,variants)
    else:
        failures = json.loads(read(a.archive/"report.json",1<<20,ARGUMENT_REPORT))["rejected"]
    summary.update(rejected=failures,inputs={k:digest(v) for k,v in variants.items()})
    report = serialized(summary)
    print(digest(report),summary["signatures"],"Sail declarations,",len(failures),"rejections",flush=True)
    check(digest(report)==ARGUMENT_REPORT,"different execution signatures")
    if a.out:
        a.out.mkdir(parents=True,exist_ok=False)
        (a.out/"report.json").write_bytes(report)
        (a.out/"calls.sail").write_bytes(source)
    else:
        check(set(p.name for p in a.archive.iterdir())=={"calls.sail","report.json"}
              and read(a.archive/"calls.sail",2<<20)==source,"changed calls")


RAM = proof.HERE/"ram_trials"


def ram_instrument(rts):
    check(digest(rts)==policy.build.RUNTIME["rts.c"],"RAM source")
    return run_checker("reconciliation/ram_trials",["instrument"],[rts,(RAM/"Observer.c.in").read_bytes()])


def ram_serialize(rows):
    return run_checker("reconciliation/ram_trials",["serialize"],[serialized(rows)])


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
    info = json.loads(stats)
    counts = info["counts"]
    check(info["rows"]==4180 and counts==dict(accessed=513,written=166,R=3878,W=4788),"RAM coverage")
    files = {name:(proof.HERE/(name+".lean")).read_text() for name in plan["files"]}
    files["ConcreteRamRows"] = source.decode()
    runner = (proof.HERE/"ConcreteRamRunner.lean").read_bytes()
    bad = {k:run_checker("reconciliation/ram_trials",[k],[data]) for k in plan["edits"]}
    check(len(set([data,*bad.values()]))==11,"ineffective control")
    output = ram_executable(a,files,"ConcreteRamRunner.lean",runner,{"memory.txt":data},bad)
    check(output==b"accepted\n"+b"rejected\n"*len(bad),"unexpected interpreter output")
    info.update(memory=plan["memory"],rts=policy.build.RUNTIME["rts.c"],object=policy.OBJECT,
                edits={k:digest(v) for k,v in bad.items()})
    print(info["rows"],"rows,",info["spans"],"spans,",counts,flush=True)
    proof.seal(a,plan["report"],files,{"spans":json.loads(spans)},info,plan["imports"],plan["false"],
               {"ConcreteRamRunner.lean":runner,"execution.txt":output,"memory.txt":data})


def main():
    p = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    stage = p.add_mutually_exclusive_group()
    stage.add_argument("--run-arguments",action="store_true",help="typecheck recorded execution arguments")
    stage.add_argument("--run-ram",action="store_true",help="replay the measured byte traces in Lean")
    if "--run-ram" in sys.argv[1:]:
        names = ("memory","lean-bin")
    elif "--run-arguments" in sys.argv[1:]:
        names = ("packet","arm","replay","switch","z3")
    else:
        names = ("packet","arm","joint","effects","build","gmp","switch","z3","memo")
    for k in names:
        p.add_argument("--"+k,type=Path,required=k in ("packet","arm","joint","effects","replay","memory"))
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    a = p.parse_args()
    if a.run_ram:
        return check_ram(a)
    if a.run_arguments:
        return check_arguments(a)
    model,runtime,raw,probes,helpers,requests,keys = generate(a)
    seed_driver,_ = trace.bank_driver(raw,model[:model.index(b"unit zexecute_")].decode(),
                                    policy.source(a.packet)[1])
    if a.out:
        check(all((a.build,a.gmp,a.switch,a.z3)),"supply --build --gmp --switch and --z3")
        with TemporaryDirectory() as tmp:
            work = Path(tmp).resolve()
            plain,pairs,seeds = native(a,work,model,runtime,raw,probes,requests,seed_driver)
            reference = ram_capture(work,a,model,runtime,raw,requests,plain)
            sail,_ = suite(extract(keys,plain,pairs))
            bank = trace.bank_requests(plain,requests,controls=True)
            print("All native links agree. Running the Sail interpreter.",flush=True)
            verdicts,independent,traffic = sail_run(a.packet,work,a.switch,a.z3,a.memo,helpers,sail,seeds,bank)
    else:
        manifest = json.loads(read(a.archive/"report.json",1<<20,REPORT))
        def pinned(k):
            return read(a.archive/k,64<<20,manifest["files"][k])
        plain,pairs,verdicts = map(pinned,("direct.log","paired.log","verdicts.txt"))
        seeds,independent,traffic,reference = map(pinned,("seeds.txt","independent.txt",
                                                         "sail-memory.txt","c-memory.txt"))
    data = assemble(keys,raw,probes,helpers,requests,plain,pairs,verdicts,seed_driver,
                    seeds,independent,traffic,reference,runtime)
    measured = digest(data["report.json"])
    print("Concrete replay",measured,flush=True)
    check(measured==REPORT,"changed corpus, source, observations or interpreter results")
    if a.out:
        a.out.mkdir(parents=True,exist_ok=False)
        for k,v in data.items():
            (a.out/k).write_bytes(v)
    else:
        check(set(p.name for p in a.archive.iterdir())==data.keys(),"archive inventory")
        for k,v in data.items():
            check(read(a.archive/k,64<<20)==v,"changed "+k)
    print("Matched 4,180 executions, 70,336 calls, 8,666 RAM accesses and 2,103 negative controls.")


if __name__=="__main__":
    main()
