#!/usr/bin/env python3
"""Run complete, unscripted Arm machines from reset using only RAM as input."""
import argparse
import json
import os
from pathlib import Path
import sys
import shutil
import subprocess
from tempfile import TemporaryDirectory

from decode_syntax import require
from top_control import MODEL, SOURCES, checked, digest, write_json
from top_correction import DERIVED, emission
from top_native import NEW_RUNTIME


HERE = Path(__file__).resolve().parent
ROOT = HERE if (HERE/"core_binding.py").is_file() else HERE.parent
sys.path.insert(0, str(ROOT))
from core_binding import encoded, run_checker
sys.path.pop(0)
READER = "reconciliation/thumb_trials"
WIDTH = "reconciliation/thumb_width"
PLAN = checked(ROOT/READER/"plan.json",
               "6351a12087a3f337139a274ce4818c7c55c09fb9890934d1adc431f02a39830b")
CONFIG = json.loads(PLAN)
FIELDS, CASES, TRACE_PINS = CONFIG["fields"], CONFIG["cases"], CONFIG["profiles"]
SUPPORT = ["thumb_machine.c", "elf.c", "rts.c", "sail.c", "sail_failure.c", "sail_config.c", "cJSON.c"]


def copy_reader(out):
    shutil.copyfile(ROOT/"core_binding.py",out/"core_binding.py")
    for name in ("Kamotsu.toml","plan.json","src"):
        source = ROOT/READER/name
        target = out/READER/name
        target.parent.mkdir(parents=True,exist_ok=True)
        if source.is_dir():
            shutil.copytree(source,target)
        else:
            shutil.copyfile(source,target)


EXTENDED = "3c02bada0e850f9ae1cbeadb1f0b6ace4dc5caf1635577d473531f458993dba7"
MODELS = {"original":MODEL, "wrapper":DERIVED, "extended":EXTENDED}
ARM_INPUTS = {**SOURCES,
    "instrs32.sail":"267096f000dd57a2a4e508b8d87e1776b2709bae21e8744061a9eadc8000379b",
    "impdefs.sail":"b392c6eedec84283c42f1c53eead6d1ca0e3378a8f24fcc22095e5da994dd87b",
    "reset.sail":"1af4dfeeae24b37fcc22f688996833e4ed71f3804d09a0232e5d8f592b71c968",
}


def abi(model):
    """Declare the observed state with the model's own concrete layouts."""
    structs = ("ProcState","SPSR_EL1_Type","SPSR_EL3_Type","ESR_EL1_Type","ESR_EL2_Type",
               "ESR_EL3_Type","SCR_EL3_Type","HCR_EL2_Type","SCTLR_EL1_Type")
    tags = [*("struct z"+k for k in structs),"enum z__InstrEnc","enum zBranchType"]
    declarations = ["void model_init(void);","void model_fini(void);","unit z__InitSystem(unit);",
                    "unit zstep_model(unit);","bool have_exception;","sail_int zSEE;",
                    "enum z__InstrEnc z__ThisInstrEnc;","enum zBranchType zBranchtypetaken;",
                    "bool z__BranchTaken;","struct zProcState zPSTATE;"]
    declarations.extend("uint64_t z"+k+";" for k in (
        "_PC R0 R1 __ThisInstr __currentCond ELR_EL1 ELR_EL3 FAR_EL1 FAR_EL2 FAR_EL3 VBAR_EL1"
    ).split())
    declarations.extend("struct z"+k+" z"+k.removesuffix("_Type")+";" for k in structs[1:])
    out = []
    for ty in tags:
        needle = ("\n"+ty+" {").encode()
        i = model.find(needle)
        require(i>=0,"missing layout "+ty)
        end = model.index(b"};",i)+2
        span = model[i+1:end].decode()
        require("{" not in span.split("{",1)[1],"nested layout "+ty)
        out.append(span)
    for d in declarations:
        signature=d
        if d in ("void model_init(void);","void model_fini(void);"):
            signature=d[:-1]
        if d=="bool have_exception;":
            signature="bool have_exception = false;"
        require(("\n"+signature+"\n").encode() in model,"missing declaration "+d)
        out.append("extern "+d)
    return "\n".join(out)+"\n"


def observe(program):
    streams = []
    for args in CASES.values():
        proc = subprocess.run([str(program), *map(str,args)], cwd=program.parent,
                              check=True,capture_output=True,timeout=60)
        require(not proc.stderr, "unexpected diagnostic "+repr(proc.stderr[:200]))
        streams.append(proc.stdout.decode("ascii"))
    return json.loads(run_checker(READER,["observations"],[PLAN,encoded(streams)]))


def record(model, obj, runtime, gmp, clang, out):
    """Execute an explicitly trusted local object and label its reset trace."""
    model, obj, runtime, gmp, clang, out = (
        Path(p).resolve() for p in (model,obj,runtime,gmp,clang,out))
    out.mkdir(parents=True,exist_ok=False)
    source, data = model.read_bytes(), obj.read_bytes()
    with TemporaryDirectory(prefix="makoto-thumb-variant.") as temp:
        work = Path(temp)
        for name,pin in NEW_RUNTIME.items():
            (work/name).write_bytes(checked(runtime/name,pin))
        (work/"thumb_abi.h").write_text(abi(source))
        shutil.copyfile(HERE/"thumb_machine.c",work/"thumb_machine.c")
        (work/"model.o").write_bytes(data)
        subprocess.run([str(clang),"-O0","-DHAVE_SETCONFIG","-I",str(gmp/"include"),*SUPPORT,
                        "model.o","-L",str(gmp/"lib"),"-lgmp","-lz","-o","machine"],
                       cwd=work,check=True)
        write_json(out/"observations.json",observe(work/"machine"))
    hashes = [digest(source),digest(data),digest((out/"observations.json").read_bytes())]
    report = json.loads(run_checker(READER,["profile"],[PLAN,encoded(hashes)]))
    write_json(out/"report.json",report)
    return report


def repair(wrapper):
    require(digest(wrapper)==DERIVED, "expected the two-edit wrapper derivative")
    sites, content = run_checker(READER,["width"],[wrapper]).split(b"\n",1)
    patch, model = content.split(b"\0",1)
    return model,patch.decode("ascii"),json.loads(sites)


def bodies(model):
    a32, a64, pc = run_checker(READER,["bodies"],[model]).decode("ascii").split("\0")
    return a32, a64, pc


def versions(raw):
    entry = b"\nunit z__InstructionExecute(unit "
    require(raw.count(entry)==1, "expected one instruction wrapper")
    start = raw.index(entry)+1
    span = slice(start,raw.index(b"\n}\n",start)+2)
    wrapper,patch = emission(raw,span)
    extended,width_patch,spans = repair(wrapper)
    models = {"original":raw,"wrapper":wrapper,"extended":extended}
    require({k:digest(v) for k,v in models.items()} == MODELS,"wrong C identities")
    return models,patch,width_patch,spans


def collect(model, runtime, gmp, clang, out, jobs):
    from concurrent.futures import ThreadPoolExecutor
    out.mkdir(parents=True,exist_ok=False)
    models,patch,width_patch,spans = versions(checked(model,MODEL))
    (out/"wrapper.patch").write_text(patch)
    (out/"width.patch").write_text(width_patch)
    write_json(out/"sites.json",spans)
    (out/"thumb_abi.h").write_text(abi(models["original"]))
    (out/"thumb_machine.c").write_bytes((HERE/"thumb_machine.c").read_bytes())
    compiler = str(clang.resolve())
    prefix = gmp.resolve()
    with TemporaryDirectory(prefix="makoto-thumb-build.") as temp:
        work = Path(temp)
        for filename,pin in NEW_RUNTIME.items():
            (work/filename).write_bytes(checked(runtime/filename,pin))
        for f in ("thumb_abi.h","thumb_machine.c"):
            shutil.copyfile(out/f,work/f)
        flags = [compiler,"-O0","-DHAVE_SETCONFIG","-I",str(prefix/"include"),"-I",str(work)]
        subprocess.run(flags+["-c",*SUPPORT],cwd=work,check=True)

        def build(name):
            folder = work/name
            folder.mkdir()
            (folder/"armv9.c").write_bytes(models[name])
            subprocess.run(flags+["-w","-Dmain=armv9main","-c","armv9.c"],cwd=folder,check=True)
            runtime_objects = [str(work/Path(f).with_suffix(".o")) for f in SUPPORT]
            subprocess.run([compiler,*runtime_objects,"armv9.o","-L",str(prefix/"lib"),
                            "-lgmp","-lz","-o","machine"],cwd=folder,check=True)
            observations = observe(folder/"machine")
            write_json(out/(name+".json"),observations)
            checked(out/(name+".json"),TRACE_PINS[name])
            print(f"{name} {len(observations)} complete reset trials",flush=True)
            return name,digest((folder/"armv9.o").read_bytes())

        with ThreadPoolExecutor(max_workers=jobs) as executor:
            objects = dict(executor.map(build,MODELS))
    report = {"model":MODELS,"objects":objects,"runtime":NEW_RUNTIME,"observations":TRACE_PINS,
              "compiler":subprocess.check_output([compiler,"--version"],text=True).splitlines()[0],
              "cases":CASES,"fields":FIELDS}
    report["files"]={p.name:digest(p.read_bytes()) for p in sorted(out.iterdir()) if p.is_file()}
    write_json(out/"collection.json",report)


def width(mode, *inputs):
    return json.loads(run_checker(WIDTH, [mode], inputs))


def width_proof(models, collection):
    choices = {name:width("choices", code, *(body.encode() for body in bodies(code)))
               for name, code in models.items()}
    traces = {name:json.loads(checked(collection/(name+".json"), pin)) for name,pin in TRACE_PINS.items()}
    return choices, width("emit", PLAN, encoded(choices), encoded(traces))


def kernel(lean_bin, folder, inputs):
    """Run Lean and its independent checker. Makoto checks the raw logs."""
    (folder/"ThumbCases.lean").write_text(inputs["cases"])
    (folder/"ThumbWidth.lean").write_bytes((HERE/"ThumbWidth.lean").read_bytes())
    checks = []
    flags = ["lean","-j1","-s262144","-M3000","-DwarningAsError=true"]
    env = dict(os.environ, LEAN_PATH=str(folder), LEAN_NUM_THREADS="1",
               PATH=str(lean_bin)+os.pathsep+os.environ["PATH"])

    def execute(cmd, negative=False):
        task = subprocess.run([str(lean_bin/cmd[0]),*cmd[1:]], cwd=folder, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        checks.append({"command":cmd,"status":task.returncode,"output":task.stdout})
        write_json(folder/"lean.json",checks)
        require(task.returncode>0 if negative else task.returncode==0,
                "unexpected prover status "+str(cmd)+" "+task.stdout[:500])
        return task.stdout

    version = execute(["lean","--version"]).strip()
    for name in ("ThumbWidth","ThumbCases"):
        execute([*flags,"-o",name+".olean",name+".lean"])
        execute(["leanchecker",name])
    (folder/"ThumbAxioms.lean").write_text(inputs["axioms"])
    reports = execute([*flags,"ThumbAxioms.lean"])
    wrong = folder/"ThumbWrong.lean"
    wrong.write_text(inputs["negative"])
    log = execute([*flags,wrong.name],True)
    ledger = width("review", inputs["axioms"].encode(), encoded(inputs["targets"]),
                   reports.encode(), log.encode())
    wrong.unlink()
    for name in ("ThumbWidth","ThumbCases"):
        (folder/(name+".olean")).unlink()
    return {"lean":version,"axioms":ledger,"false_observations":inputs["edits"]}


def audit(arm, model, collection, lean_bin, out):
    out.mkdir(parents=True, exist_ok=False)
    manifest = (collection/"collection.json").read_bytes()
    config = encoded({"model":MODELS,"runtime":NEW_RUNTIME})
    for name,pin in width("manifest", PLAN, config, manifest).items():
        checked(collection/name,pin)
    order = ("fetch.sail","v8_base.sail","instrs32.sail","elfmain.sail",
             "prelude.sail","impdefs.sail","reset.sail")
    require(set(order)==set(ARM_INPUTS), "Sail source inventory")
    uses = width("sail", *(checked(arm/"src"/k,ARM_INPUTS[k]) for k in order))
    models,first,second,sites = versions(checked(model,MODEL))
    require((collection/"wrapper.patch").read_text()==first and
            (collection/"width.patch").read_text()==second,"wrong patch")
    require(json.loads((collection/"sites.json").read_bytes())==sites,"width span identity")
    require((collection/"thumb_abi.h").read_text()==abi(models["original"]),"changed ABI")
    require((collection/"thumb_machine.c").read_bytes()==(HERE/"thumb_machine.c").read_bytes(),
            "changed controller")
    plans,inputs = width_proof(models, collection)
    del models
    write_json(out/"differences.json", inputs["differences"])
    proof = kernel(lean_bin,out,inputs)
    copy_reader(out)
    shutil.copytree(ROOT/WIDTH/"src",out/WIDTH/"src")
    shutil.copyfile(ROOT/WIDTH/"Kamotsu.toml",out/WIDTH/"Kamotsu.toml")
    for file in ("thumb_reset.py","thumb_machine.c","top_control.py","top_lower.py","top_reader.py",
                 "top_correction.py","top_native.py","decode_syntax.py"):
        shutil.copyfile(HERE/file,out/file)
    report = {**inputs["summary"],"collection":digest(manifest),"model":MODELS,"sources":ARM_INPUTS,
              "choices":plans,"source_width_uses":uses,"trace":TRACE_PINS,
              "distinct_rows":inputs["distinct"],"proof":proof}
    report["files"] = {str(p.relative_to(out)):digest(p.read_bytes())
                       for p in sorted(out.rglob("*")) if p.is_file()}
    write_json(out/"report.json",report)
    print(f"{len(proof['axioms'])} proof checks, {report['trials']} complete reset trials, "
          f"{report['states']} rows, {len(proof['false_observations'])} false observations rejected")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model",required=True,type=Path)
    parser.add_argument("--runtime",type=Path)
    parser.add_argument("--gmp",type=Path)
    parser.add_argument("--clang",type=Path)
    parser.add_argument("--collection",type=Path,help="audit a previously recorded reset collection")
    parser.add_argument("--arm",type=Path)
    parser.add_argument("--lean-bin",type=Path)
    parser.add_argument("--output",required=True,type=Path)
    parser.add_argument("--jobs",type=int,choices=(1,2),default=1)
    parser.add_argument("--object",type=Path,help="execute an explicitly trusted local object as a variant")
    args=parser.parse_args()
    if args.collection is not None:
        if not args.arm or not args.lean_bin or args.object or args.runtime or args.gmp or args.clang:
            parser.error("use --arm and --lean-bin with --collection, omitting recording options")
        return audit(args.arm,args.model,args.collection,args.lean_bin.resolve(),args.output.resolve())
    if args.arm or args.lean_bin or not (args.runtime and args.gmp and args.clang):
        parser.error("recording requires --runtime, --gmp and --clang. Use --collection for an audit")
    if args.object is not None:
        print(record(args.model,args.object,args.runtime,args.gmp,args.clang,args.output))
        return
    collect(args.model,args.runtime,args.gmp,args.clang,args.output.resolve(),args.jobs)


if __name__ == "__main__":
    main()
