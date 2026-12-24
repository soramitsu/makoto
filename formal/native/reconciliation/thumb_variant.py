"""Compare an additional trusted local model build with the three frozen reset profiles.

The caller supplies the model source and its compiled object together. This
records both identities and executes the supplied object. The matching profile
describes the observations and does not authenticate object provenance.
"""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from thumb_reset import CASES, FIELDS, HERE, NEW_RUNTIME, TRACE_PINS, abi, checked, digest, trial, write_json


def record(model, obj, runtime, gmp, clang, out):
    model, obj, runtime, gmp, clang, out = (
        Path(p).resolve() for p in (model,obj,runtime,gmp,clang,out))
    out.mkdir(parents=True,exist_ok=False)
    source = model.read_bytes()
    object_data = obj.read_bytes()
    names = ["thumb_machine.c","elf.c","rts.c","sail.c","sail_failure.c","sail_config.c","cJSON.c"]
    with TemporaryDirectory(prefix="makoto-thumb-variant.") as temp:
        work = Path(temp)
        for name,pin in NEW_RUNTIME.items():
            (work/name).write_bytes(checked(runtime/name,pin))
        (work/"thumb_abi.h").write_text(abi(source))
        (work/"thumb_machine.c").write_bytes((HERE/"thumb_machine.c").read_bytes())
        (work/"model.o").write_bytes(object_data)
        subprocess.run([str(clang),"-O0","-DHAVE_SETCONFIG","-I",str(gmp/"include"),*names,
                        "model.o","-L",str(gmp/"lib"),"-lgmp","-lz","-o","machine"],
                       cwd=work,check=True)
        traces={key:trial(work/"machine",scenario) for key,scenario in CASES.items()}
    write_json(out/"observations.json",traces)
    identity=digest((out/"observations.json").read_bytes())
    result={"source":digest(source),"object":digest(object_data),"trace":identity,
            "profiles":[name for name,pin in TRACE_PINS.items() if pin==identity],
            "trials":len(traces),"fields":len(FIELDS),
            "steps":sum(len(rows)-1 for rows in traces.values())}
    write_json(out/"report.json",result)
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ("model","object","runtime","gmp","clang","output"):
        parser.add_argument("--"+key,required=True,type=Path)
    args=parser.parse_args()
    print(record(args.model,args.object,args.runtime,args.gmp,args.clang,args.output))


if __name__=="__main__":
    main()

