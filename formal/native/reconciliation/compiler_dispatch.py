"""Re-read a fresh full model against the already kernel-checked dispatch inputs."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import compiler_execution as compiler
import nofold_helpers
import dispatch_audit as audit
import regenerated_census as census
import regenerated_handlers as handlers

gen, read, check = compiler.gen, audit.pin.read, audit.check


def selection(packet, model, original, work, gmp):
    src = audit.dispatch_source.read(packet/"inputs/new/arm-v9.4-a")
    emitted = audit.dispatch_c.read(model)
    stats = audit.dispatch_checks.compare(src,emitted)
    check(stats==original["dispatch"],"different dispatch fields or target set")
    files = audit.dispatch_proof.modules(src,emitted)
    files["DispatchClassification"] = audit.dispatch_proof.classification(src[0])
    for k,s in files.items():
        check(gen.digest(s.encode())==original["modules"][k],"different Lean input "+k)
    print("Matched",len(files),"generated dispatch modules.",flush=True)
    probe = audit.dispatch_probe.run(packet,work,gmp,model,src,emitted)
    ref = original["probe"]
    check({**ref,"harness":probe["harness"]}==probe,"different handler calls or arguments")
    return dict(model=gen.digest(model),modules={k:original["modules"][k] for k in files},
                dispatch=stats,probe=probe)


def retail(packet, model, base):
    src = packet/"inputs/new/arm-v9.4-a"
    _,data,_=audit.pin.arm(src,"new")
    obs=json.loads(read(base/"arm64/observations.json",1<<20,audit.pin.OBSERVATIONS))
    audit.pin.reached(data,obs)
    report=handlers.read_handlers(handlers.read_proofs(base),obs,data,model,src/"src/instrs64.sail",current=True)
    old=json.loads((packet/"arm64/handler-new.json").read_bytes())
    check(report["exports"]==old["exports"],"different proof exports")
    return report


def changes(packet, model):
    old = read(packet/"toolchain/arm-v9.4-a/armv9.c",512<<20,audit.MODEL)
    bindings = json.loads((packet/"arm64/replay/observations.json").read_bytes())["bindings"]
    groups = {k:[entry[0] for entry in ids.values()] for k,ids in bindings.items()}
    groups["dispatch"] = sorted(k for k in census.index(old) if k.startswith("z__Decode")
                                and not k.startswith("z__DecodeExecute"))
    report=census.inventory(old,model,groups,complete=True)
    print("Definitions compared to stock",report["totals"],flush=True)
    return report


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ("packet","build","base","dispatch","tests","out","gmp"):
        p.add_argument("--"+key,type=Path,required=True)
    p.add_argument("--profile",choices=("fixed","no-fold"),required=True)
    p.add_argument("--select",choices=("inventory","dispatch","retail"),default=None)
    args=p.parse_args()
    path,sha=compiler.certify(args.packet,args.build,args.tests,args.profile)
    model=path.read_bytes()
    check(sha==gen.digest(model),"different model")
    if args.select:
        args.out.mkdir(exist_ok=True)
    else:
        args.out.mkdir()
    if args.select in (None,"dispatch"):
        original=json.loads(read(args.dispatch/"report.json",2<<20,audit.REPORT))
        with TemporaryDirectory(prefix="variant-") as tmp:
            report=selection(args.packet,model,original,Path(tmp).resolve(),args.gmp.resolve())
        gen.write(args.out/"dispatch.json",report)
    if args.select in (None,"retail"):
        if args.profile=="no-fold":
            with nofold_helpers.control(args.packet,model):
                report=retail(args.packet,model,args.base)
        else:
            report=retail(args.packet,model,args.base)
        (args.out/"handlers.json").write_bytes(handlers.canonical(report))
    if args.select in (None,"inventory"):
        gen.write(args.out/"inventory.json",changes(args.packet,model))


if __name__=="__main__":
    main()
