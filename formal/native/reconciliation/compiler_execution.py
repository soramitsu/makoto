"""Qualify fresh Arm translations from local Sail builds on the same inputs.

Run only on trusted local source. The separate corrected profile applies
the pinned wrapper repair in a temporary directory.
The short reset trials and uninterrupted retail run use separate entry
drivers and the very same Arm object file.
"""
import argparse
import sys
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import nullcontext

import regenerated_tokens as gen
from path_evidence import digest
import thumb_reset

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from core_binding import encoded, run_checker
sys.path.pop(0)

CHECKER = "reconciliation/compiler_inputs"

check = gen.check
SOURCE = "d380f1f1990f292ebc5477c9a2a55cdcf7c1c8fe6185a1f400cd1b02eefed96f"

READS = "98e77c9cd278d1a351fbde92be11c3f637d77e7c4d3f560b0828b5e4f7c4b436"


def evidence(packet, tests):
    prior = gen.read(packet/"toolchain/inputs.json", 1 << 20, SOURCE)
    reports = gen.read(tests/"report.json", 1 << 20, READS)
    return prior, reports, json.loads(prior)["arm"]


def certify(packet, build, tests, profile):
    check(profile in ("fixed", "no-fold"), "unrecognized compiler profile")
    prior, reports, arm = evidence(packet, tests)
    flags = gen.arguments(arm, no_constant_fold=profile == "no-fold")
    identity = run_checker(CHECKER, ["verify", profile], [prior, reports, encoded(flags)],
                           trailing=[build])
    return build/"arm-v9.4-a/c/armv9.c", identity.decode("ascii")


def controls():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", action="store_true", required=True)
    parser.add_argument("--packet", type=Path, required=True)
    parser.add_argument("--tests", type=Path, required=True)
    args = parser.parse_args()
    prior, reports, arm = evidence(args.packet, args.tests)
    inputs = [prior, reports, encoded(gen.arguments(arm)), encoded(gen.arguments(arm, no_constant_fold=True))]
    print(run_checker(CHECKER, ["controls"], inputs).decode(), end="")


def view(mode, *items, variant=()):
    raw = [item if isinstance(item,bytes) else encoded(item) for item in items]
    return json.loads(run_checker("reconciliation/compiler_views", [mode,*variant], raw))


def selection(packet, code, dispatch, *, gmp=None, archive=None):
    import dispatch_audit as audit
    original = audit.pin.read(dispatch/"report.json",2<<20,audit.REPORT)
    src = audit.read_source(packet/"inputs/new/arm-v9.4-a")
    emitted = audit.dispatch_c.read(code)
    stats = audit.paired("compare",src,emitted)
    files = audit.paired("modules",src,emitted)
    files["DispatchClassification"] = audit.classification(src[0])
    if archive is not None:
        # Compute the expected streams without executing any saved code.
        harness = audit.harness(code,emitted[4],src[0])
        request,response,report = audit.probe_streams(src,emitted[3])
        probe = dict(report,harness=digest(harness),requests=digest(request),responses=digest(response))
        return view("archived",original,stats,files,probe,code,archive.read_bytes())
    hashes = view("modules",original,stats,files)
    print("Matched",len(hashes),"generated dispatch modules.",flush=True)
    with TemporaryDirectory(prefix="variant-") as tmp:
        probe = audit.run_probe(packet,Path(tmp).resolve(),gmp.resolve(),code,src,emitted)
    return view("dispatch",original,stats,files,probe,code)


def inspect(args, code):
    import dispatch_audit as audit
    import nofold_helpers
    import regenerated_handlers as handlers
    packet = args.packet
    args.out.mkdir(exist_ok=bool(args.select))
    if args.select in (None,"dispatch"):
        report = selection(packet,code,args.dispatch,gmp=args.gmp)
        gen.write(args.out/"dispatch.json",report)
    if args.select in (None,"retail"):
        src = packet/"inputs/new/arm-v9.4-a"
        with nofold_helpers.control(packet,code) if args.profile=="no-fold" else nullcontext():
            _,data,_ = audit.pin.arm(src,"new")
            obs = json.loads(audit.pin.read(args.base/"arm64/observations.json",1<<20,audit.pin.OBSERVATIONS))
            audit.pin.reached(data,obs)
            report = handlers.read_handlers(handlers.read_proofs(args.base),obs,data,code,
                                            src/"src/instrs64.sail",current=True)
        prior = (packet/"arm64/handler-new.json").read_bytes()
        (args.out/"handlers.json").write_bytes(handlers.canonical(view("exports",prior,report)))
    if args.select in (None,"inventory"):
        stock = audit.pin.read(packet/"toolchain/arm-v9.4-a/armv9.c",512<<20,audit.MODEL)
        bindings = json.loads((packet/"arm64/replay/observations.json").read_bytes())["bindings"]
        inventory = view("inventory",bindings,stock,code)
        print("Definitions compared to stock",inventory["totals"],flush=True)
        gen.write(args.out/"inventory.json",inventory)


def compile_local(args, work, target, code, identity, patch):
    import regenerated_run as native
    gmp = args.gmp.resolve(strict=True)
    gen.stage_library(args.packet/"inputs/releases/sail-0.19.tbz",work/"lib")
    files = native.prepare(work,code,work/"lib",True,True)
    prior = (args.packet/"native/continuous/build.json").read_bytes()
    checked = view("prepare",prior,files,variant=(args.profile,identity))
    print("Compiling",identity,flush=True)
    native.compile_model(work,gmp)
    obj = work/"armv9.o"
    program = native.link(work,gmp,True)
    proof = dict(inputs=checked,object_sha256=gen.file_sha(obj),executable_sha256=gen.file_sha(program))
    if patch is not None:
        proof["patch"] = digest(patch.encode())
    gen.write(target/"build.json",proof)
    if patch is None:
        reset = thumb_reset.record(work/"armv9.c",obj,work/"lib",gmp,"/usr/bin/clang",target/"thumb")
        print("Reset observations",reset,flush=True)
    return program


def run(args):
    import regenerated_run as native
    corrected = args.profile=="corrected"
    patch = None
    if corrected:
        import top_correction
        import top_control
        identity = top_correction.DERIVED
        if args.out:
            raw = native.load_model(args.packet/"toolchain/arm-v9.4-a/armv9.c",True)
            span = top_control.c_index(raw)["z"+top_correction.NAME]
            code,patch = top_correction.emission(raw,span)
    else:
        path,identity = certify(args.packet,args.build,args.tests,args.profile)
        code = path.read_bytes()
        check(identity==digest(code),"model changed")
        if args.dispatch:
            return inspect(args,code)
    target = (args.out or args.archive).resolve()
    with TemporaryDirectory(prefix="dispatch-corrected-") if corrected else nullcontext() as temp:
        if args.out:
            target.mkdir()
            work = Path(temp).resolve() if corrected else target/"native"
            if not corrected:
                work.mkdir()
            program = compile_local(args,work,target,code,identity,patch)
        if not args.evidence:
            return
        machine = args.evidence/"niuepay-machine"
        original = machine/"continuous"
        trial = native.split.propose(args.evidence)
        prior = native.reference(trial,original)
        if args.out:
            print("Continuous execution",flush=True)
            native.execute(program,trial,target/"run","continuous",1)
    stats = native.verify(trial,prior,original,machine/"retail-steps",target/"run","continuous",True)
    expected = (args.packet/"native/continuous/report.json").read_bytes()
    variant = args.profile,identity
    if args.out:
        report = view("observed",expected,native.versions(True),stats,variant=variant)
        gen.write(target/"report.json",report)
    else:
        view("replay",expected,native.versions(True),stats,(target/"report.json").read_bytes(),variant=variant)
    print("Matched",stats["steps"],"retired steps and",stats["packet_bytes"],"bytes. Final PC",hex(stats["final_pc"]))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet",type=Path,required=True)
    p.add_argument("--profile",choices=("fixed","no-fold","corrected"),required=True)
    output = p.add_mutually_exclusive_group(required=True)
    output.add_argument("--out",type=Path)
    output.add_argument("--archive",type=Path,help="recheck a corrected run without compiling or executing it")
    for key in ("build","gmp","tests","dispatch","base","evidence"):
        p.add_argument("--"+key,type=Path)
    p.add_argument("--select",choices=("inventory","dispatch","retail"))
    args = p.parse_args()
    if args.out and not args.gmp:
        p.error("supply --gmp for local execution")
    if args.profile=="corrected":
        if not args.evidence or args.build or args.tests or args.dispatch:
            p.error("use --evidence with the corrected profile and omit --build, --tests and --dispatch")
    elif args.archive or not args.build or not args.tests:
        p.error("supply --build, --tests and --out for compiler variants")
    if args.dispatch and (not args.base or args.evidence):
        p.error("supply --base with --dispatch and run --evidence separately")
    if not args.dispatch and (args.select or args.base):
        p.error("supply --dispatch to inspect compiler inputs")
    run(args)


if __name__=="__main__":
    controls() if "--controls" in sys.argv else main()
