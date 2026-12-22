#!/usr/bin/env python3
"""Run complete, unscripted Arm machines from reset using only RAM as input."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from decode_syntax import require
from top_control import MODEL, SOURCES, checked, source, write_json
from top_correction import DERIVED, emission
from top_native import NEW_RUNTIME
from thumb_patch import PC, A32, A64, body, digest, repair


HERE = Path(__file__).resolve().parent
EXTENDED = "3c02bada0e850f9ae1cbeadb1f0b6ace4dc5caf1635577d473531f458993dba7"
MODELS = {"original":MODEL, "wrapper":DERIVED, "extended":EXTENDED}
ARM_INPUTS = {**SOURCES,
    "instrs32.sail":"267096f000dd57a2a4e508b8d87e1776b2709bae21e8744061a9eadc8000379b",
    "impdefs.sail":"b392c6eedec84283c42f1c53eead6d1ca0e3378a8f24fcc22095e5da994dd87b",
    "reset.sail":"1af4dfeeae24b37fcc22f688996833e4ed71f3804d09a0232e5d8f592b71c968",
}
FIELDS = (
    "pc r0 r1 enc opcode cond taken branch exception elr1 elr3 spsr1 spsr3 "
    "esr1 esr2 esr3 far1 far2 far3 scr hcr sctlr1 vbar1 "
    "A ALLINT BTYPE D DIT E EL EXLOCK F GE I IL IT J M N PAN PM PPEND Q SM SP SS "
    "SSBS T TCO UAO V Z ZA nRW see"
).split()

# Steps after the EL3 ERET, Thumb flag, then the two first halfwords in memory order.
CASES = {
    "mov": (3,1,0x2007,0x2011),
    "nop": (1,1,0xbf00,0x2011),
    "branch": (2,1,0xe001,0x2011),
    "self": (2,1,0xe7fe,0x2011),
    "cbz": (2,1,0xb108,0x2011),
    "cbnz": (2,1,0xb908,0x2011),
    "beq": (1,1,0xd001,0x2011),
    "bne": (1,1,0xd101,0x2011),
    "svc": (3,1,0xdf01,0x2011),
    "udf": (1,1,0xde00,0x2011),
    "bkpt": (1,1,0xbe01,0x2011),
    "nop_w": (1,1,0xf3af,0x8000),
    "arm_mov": (1,0,0x0007,0xe3a0),
    "arm_svc": (1,0,0x0001,0xef00),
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


def trial(program, case):
    proc = subprocess.run([str(program), *map(str,case)], cwd=program.parent,
                          check=True,capture_output=True,timeout=60)
    require(not proc.stderr, "unexpected diagnostic "+repr(proc.stderr[:200]))
    rows=[]
    for line in proc.stdout.splitlines():
        values=list(map(int,line.split()))
        require(len(values)==len(FIELDS), "wrong machine row length")
        rows.append(dict(zip(FIELDS,values)))
    require(len(rows)==12+case[0],"incomplete reset run")
    return rows


TRACE_PINS = {
    "original":"85d6a9574fe5024bff85a22228a3a6773fe72e80af4fba3061a0202e8ae4dee6",
    "wrapper":"e17226c0c987fc9340e04c6a6caa2fdb450d383d99b5af6bf6738752dafa07cc",
    "extended":"9abd89b669a2bf25eff464459021372c94ca7b862dcf5dc331fdea05a245300f",
}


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
        support = ["thumb_machine.c","elf.c","rts.c","sail.c","sail_failure.c","sail_config.c","cJSON.c"]
        subprocess.run(flags+["-c",*support],cwd=work,check=True)

        def build(name):
            folder = work/name
            folder.mkdir()
            (folder/"armv9.c").write_bytes(models[name])
            subprocess.run(flags+["-w","-Dmain=armv9main","-c","armv9.c"],cwd=folder,check=True)
            runtime_objects = [str(work/Path(f).with_suffix(".o")) for f in support]
            subprocess.run([compiler,*runtime_objects,"armv9.o","-L",str(prefix/"lib"),
                            "-lgmp","-lz","-o","machine"],cwd=folder,check=True)
            observations = {label:trial(folder/"machine",case) for label,case in CASES.items()}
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


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model",required=True,type=Path)
    parser.add_argument("--runtime",required=True,type=Path)
    parser.add_argument("--gmp",required=True,type=Path)
    parser.add_argument("--clang",required=True,type=Path)
    parser.add_argument("--output",required=True,type=Path)
    parser.add_argument("--jobs",type=int,choices=(1,2),default=1)
    args=parser.parse_args()
    collect(args.model,args.runtime,args.gmp,args.clang,args.output.resolve(),args.jobs)


if __name__ == "__main__":
    main()

