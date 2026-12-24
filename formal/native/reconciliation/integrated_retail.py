"""Re-execute the complete retail image with the joint runtime repairs."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import regenerated_run as run
import integrated_build as base
import integrated_policy as policy
from integrated_observations import RECORDERS

RUNTIME = base.RUNTIME
MANIFESTS = {
    "integrated":"4b0fbd1ed94801fe8c5d483c794659bcb4b478f9c4fd04ea92778b35798bc803",
    "constraint-policy":"8efa184df05b070abc69620f8e47b7b657d7a5a0e9a17fe40ba57156d86cef06",
}


def record(output,trial,build,gmp,profile):
    model = run.pinned(build/"armv9.c",512<<20,profile.MODEL)
    files = {k:run.pinned(build/"lib"/k,1<<20,v) for k,v in RUNTIME.items()}
    files["rts.c"] = run.instrument(files["rts.c"])
    files.update(run.adapter(model,True))
    files["armv9.o"] = run.pinned(build/"armv9.o",128<<20,profile.OBJECT)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        for name,raw in files.items():
            (work/name).write_bytes(raw)
        prog = run.link(work,gmp,True)
        info = dict(inputs={k:run.digest(v) for k,v in files.items()},
                    model=profile.MODEL,exe=run.digest(prog.read_bytes()))
        run.whole.write(output/"build.json",info)
        print("Starting integrated continuous run",flush=True)
        run.execute(prog,trial,output/"run","continuous",1)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--evidence",type=Path,required=True)
    p.add_argument("--build",type=Path)
    p.add_argument("--gmp",type=Path)
    p.add_argument("--policy",action="store_true")
    m = p.add_mutually_exclusive_group(required=True)
    m.add_argument("--out",type=Path)
    m.add_argument("--archive",type=Path)
    a = p.parse_args()
    profile = policy if a.policy else base
    machine = a.evidence/"niuepay-machine"
    original = machine/"continuous"
    print("Rechecking source ledger, boot image and reference",flush=True)
    trial = run.split.propose(a.evidence)
    prior = run.reference(trial,original)
    if a.out:
        run.check(a.build and a.gmp,"need --build and --gmp")
        a.out.mkdir()
        record(a.out,trial,a.build,a.gmp,profile)
    root = a.out or a.archive
    report = run.versions(True) | dict(profile="constraint-policy" if a.policy else "integrated",model_sha256=profile.MODEL,
                 object_sha256=profile.OBJECT,runtime_sources=RUNTIME)
    build_info = run.json.loads(run.pinned(root/"build.json",1<<20,MANIFESTS[report["profile"]]))
    run.check(build_info["exe"]==RECORDERS[report["profile"]] and
              build_info["model"]==profile.MODEL and build_info["inputs"]["armv9.o"]==profile.OBJECT
              and build_info["inputs"]["sail.c"]==RUNTIME["sail.c"],"wrong recorder")
    report.update(run.verify(trial,prior,original,machine/"retail-steps",root/"run","continuous",True))
    if a.out:
        run.whole.write(root/"report.json",report)
    else:
        expected = run.json.dumps(report,sort_keys=True,indent=2,allow_nan=False)+"\n"
        run.check((root/"report.json").read_bytes()==expected.encode(),"different retail report")
    print(report["steps"],"instructions and",report["packet_bytes"],"bytes matched")


if __name__=="__main__":
    main()
