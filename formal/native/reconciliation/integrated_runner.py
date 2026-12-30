"""Observe retail runs or rebuild their independent Lean instruction replay."""
import argparse
import json
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import integrated_build as joint
import integrated_policy as policy
from operand_proofs import base, check, read, digest, run_checker, serialized

CHECKER = "reconciliation/retail_views"
HERE = Path(__file__).resolve().parent
NATIVE = ("RetailDecode","RetailDelta","RetailBytes","RetailBackend","RetailRunner")
SCHEDULE = "82f0dd9c97d11adbd4190adeb2efcf926b1ddab62d2d1fbebe24f59bc74e8866"
REPORT = "408fa6303f1248a1e9553d000bdd8bc26afa01c07fbb129c8389d20d04af19da"
REFERENCE = "9a9c7ca0fab1606ef5f2c78f1f8961012f2d57193e02921f87e659d314f780dc"
BUILD = "65ef389e6cfc83afb930f6ea54a6ec6055b803ab57762d7eb9a95280bc0fa2a6"
RECORDERS = {
    "integrated":"bcd954a3055ba6568d310a212ba54f725af62387272cde9979ce20f741984601",
    "constraint-policy":"f6f7eb80dddc4e94b0211b65af2615640a4a481148846574c4a6020938283b9c",
}
OBSERVATIONS = "d209fb01c9589316ad0c7ea58b3aea5913ec897048bbb495414b9f9ef50d49f8"
MANIFESTS = {
    "integrated":"4b0fbd1ed94801fe8c5d483c794659bcb4b478f9c4fd04ea92778b35798bc803",
    "constraint-policy":"8efa184df05b070abc69620f8e47b7b657d7a5a0e9a17fe40ba57156d86cef06",
}


def profiles():
    rows = {name: dict(model=profile.MODEL, object=profile.OBJECT,
                       report=profile.REPORT, recorder=RECORDERS[name])
            for name, profile in (("integrated", joint), ("constraint-policy", policy))}
    return serialized(dict(rows, runtime=joint.RUNTIME))


def expected(packet):
    root = packet / "native/continuous"
    inputs = [profiles(), read(root / "report.json", 1 << 20, REFERENCE),
              read(root / "build.json", 1 << 20, BUILD)]
    data = run_checker(CHECKER, ["expected"], inputs)
    items = {k: v.encode() for k, v in json.loads(data).items()}
    check(digest(items["report.json"]) == OBSERVATIONS, "changed observation report")
    return data, items


def recordings(records, data):
    if records:
        for label, profile in (("retail", "integrated"), ("policy-retail", "constraint-policy")):
            count = run_checker(CHECKER, ["recording", profile], [data], trailing=[records / label])
            print("Checked", int(count), "recorded streams for", profile, flush=True)


def observations(a):
    data, items = expected(a.packet)
    print("Continuous reference", OBSERVATIONS, flush=True)
    recordings(a.records, data)
    if a.out:
        check(a.records, "fresh comparison needs both sets of --records")
        a.out.mkdir()
        for name, text in items.items():
            (a.out / name).write_bytes(text)
    else:
        run_checker(CHECKER, ["archive"], [data], trailing=[a.archive])


def record(run, output, trial, build, gmp, profile):
    model = run.pinned(build / "armv9.c", 512 << 20, profile.MODEL)
    files = {k: run.pinned(build / "lib" / k, 1 << 20, v) for k, v in joint.RUNTIME.items()}
    files["rts.c"] = run.instrument(files["rts.c"])
    files.update(run.adapter(model, True))
    files["armv9.o"] = run.pinned(build / "armv9.o", 128 << 20, profile.OBJECT)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        for name, raw in files.items():
            (work / name).write_bytes(raw)
        prog = run.link(work, gmp, True)
        info = dict(inputs={k: digest(v) for k, v in files.items()},
                    model=profile.MODEL, exe=digest(prog.read_bytes()))
        run.split.write(output / "build.json", info)
        print("Starting integrated continuous run", flush=True)
        run.execute(prog, trial, output / "run", "continuous", 1)


def retail(a):
    import regenerated_run as run
    profile = policy if a.policy else joint
    name = "constraint-policy" if a.policy else "integrated"
    machine = a.evidence / "niuepay-machine"
    original = machine / "continuous"
    print("Rechecking source ledger, boot image and reference", flush=True)
    trial = run.split.propose(a.evidence)
    prior = run.reference(trial, original)
    if a.out:
        check(a.build and a.gmp, "need --build and --gmp")
        a.out.mkdir()
        record(run, a.out, trial, a.build, a.gmp, profile)
    root = a.out or a.archive
    build = run.pinned(root / "build.json", 1 << 20, MANIFESTS[name])
    stats = run.verify(trial, prior, original, machine / "retail-steps", root / "run", "continuous", True)
    report = run_checker(CHECKER, ["observed", name],
                         [profiles(), build, serialized(run.versions(True)), serialized(stats)])
    if a.out:
        (root / "report.json").write_bytes(report)
    else:
        check(read(root / "report.json", 1 << 20) == report, "different retail report")
    print(stats["steps"], "instructions and", stats["packet_bytes"], "bytes matched")


def schedule(root):
    data = run_checker(CHECKER, ["schedule"], [], trailing=[root / "run"])
    check(digest(data) == SCHEDULE, "wrong replay history")
    return data


def execute(lean,records,boot,expected,sources):
    from core_binding import checker_path
    driver = HERE/"step_project/runner.sh"
    tools = dict(os.environ, STEP_PROJECT=str(checker_path("reconciliation/step_project")),
                 STEP_CONTROLS=str(checker_path("reconciliation/step_controls")))
    with TemporaryDirectory() as tmp:
        parent = Path(tmp)
        out = parent/"lean"
        logs = base.dispatch_audit.replay({k:v.decode() for k,v in sources.items()},out,lean.resolve(),1)
        # Prior modules use fully qualified names in the seven print commands.
        prints = {k:v.decode().replace("#print axioms NiuePay."+k+".","#print axioms ")
                  for k,v in sources.items()}
        check(base.dispatch_audit.verified(prints,logs)==7,"unexpected Lean dependency list")
        modules = parent/"modules"
        modules.write_bytes(serialized({k:v.decode() for k,v in sources.items()}))
        subprocess.run(["sh",driver,"compile",lean,out,modules],check=True,env=tools)
        runner = out/"check-steps"
        result = {}
        for label in ("retail","policy-retail"):
            scratch = parent/label
            scratch.mkdir()
            root = records/label/"run"
            (scratch/"boot").write_bytes(boot)
            (scratch/"expected").write_bytes(expected.encode())
            subprocess.run(["sh",driver,"execute",runner,root,scratch],check=True,env=tools)
            answer = json.loads((scratch/"execution").read_bytes())
            check(read(scratch/"schedule",82<<20)==schedule(records/label),"schedule mismatch")
            controls = json.loads((scratch/"controls").read_bytes())
            result[label] = dict(execution=answer,controls=controls)
            print(label,answer["steps"],"steps,",len(controls),"damaged streams rejected",flush=True)
        return result


def replay(a):
    data, items = expected(a.packet)
    ref = json.loads(items["integrated-report.json"])
    sources = {k: read(HERE / (k + ".lean"), 1 << 20) for k in NATIVE}
    recordings(a.records, data)
    if a.out:
        check(a.request and a.lean_bin and a.records, "need --request, --lean-bin and --records")
        request = read(a.request, 51 << 20, ref["boot_sha256"])
        results = execute(a.lean_bin, a.records, request, ref["result"], sources)
    else:
        check(not a.lean_bin and not a.request, "archive mode does not run the native interpreter")
        request = read(a.archive / "request", 51 << 20, ref["boot_sha256"])
        results = json.loads(read(a.archive / "report.json", 1 << 20, REPORT))["runs"]
        if a.records:
            for label in ("retail", "policy-retail"):
                schedule(a.records / label)
    modules = {k: v.decode() for k, v in sources.items()}
    report = run_checker(CHECKER, ["runner"], [
        items["integrated-report.json"], serialized(modules), request, serialized(results),
        items["report.json"]])
    print("Independent execution", digest(report), flush=True)
    check(digest(report) == REPORT, "different independent replay")
    if a.out:
        a.out.mkdir()
        (a.out / "request").write_bytes(request)
        (a.out / "report.json").write_bytes(report)
    else:
        check({p.name for p in a.archive.iterdir()} == {"report.json", "request"} and
              read(a.archive / "report.json", 1 << 20) == report, "runner archive drift")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--observations", action="store_true", help="derive both continuous recording manifests")
    mode.add_argument("--retail", action="store_true", help="replay one recording against the retail image")
    p.add_argument("--policy", action="store_true", help="use the constraint-policy object with --retail")
    for key in ("packet", "records", "request", "lean-bin", "evidence", "build", "gmp"):
        p.add_argument("--" + key, type=Path)
    dest = p.add_mutually_exclusive_group(required=True)
    dest.add_argument("--out", type=Path)
    dest.add_argument("--archive", type=Path)
    a = p.parse_args()
    if a.retail:
        if not a.evidence or any((a.packet, a.records, a.request, a.lean_bin)):
            p.error("use --evidence for --retail, omit packet and runner inputs")
        return retail(a)
    if not a.packet or any((a.evidence, a.build, a.gmp, a.policy)):
        p.error("supply --packet and omit live recorder options")
    if a.observations and (a.lean_bin or a.request):
        p.error("omit --lean-bin and --request for --observations")
    return observations(a) if a.observations else replay(a)


if __name__ == "__main__":
    main()
