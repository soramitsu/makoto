"""Qualify a release with both an arithmetic loop and nested pair loans.

Archive validation is data-only. Supply local tools for a fresh release
and --interpreter for the production interpreter differential check.
"""
import argparse
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import corevc_native as native

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
ARCHIVE = "39e11af694814b764780b3429f6b9049f34bc38ec16499bc5add266999910e02"
COMPILER = "397fa13b7835d1847ee53d1553a181b15cdf76d772ef35d3f4295d0febeae3c3"
OBSERVER = "cfd30c1073c8d266aab94b52d31535387f16a8790cc91974e371c0b1ccb2c914"
MUTATIONS = (
    (b"p.right.bytes[1] =", b"p.right.bytes[6] =", "main::relay#s7.bounds.1"),
    (b"x as int > 0", b"x as int > 1", "main::count#s4.precondition.1"),
    (b"&p[0]", b"&p[1]", "main::dispatch#s2.disjoint.1"),
)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def validate(folder, *, archive=ARCHIVE, fixture='LoanCounter.mkt', total=24):
    files = {}
    for path in folder.rglob("*"):
        require(not path.is_symlink(), "indirect archive member")
        if path.is_file():
            files[path.relative_to(folder).as_posix()] = path.read_bytes()
    hashes = {k: digest(v) for k, v in files.items()}
    require(digest(json.dumps(hashes, sort_keys=True).encode()) == archive, "changed release archive")
    require(files["main.mkt"] == (HERE/fixture).read_bytes() and
            not files["main.spec.mkt"], "different program")
    core = files["core.json"]
    info = json.loads(files["inventory.json"])
    doc = json.loads(files["arith.ofuda"])
    tagged = native.production.tagged
    require(native.production.canonical(json.loads(core)) == core and
            info["core"] == doc["core"] == tagged("core", core) and
            doc["artifact"]["digest"] == tagged("artifact", files["arith"]) and
            info["rules"] == doc["toolchain"]["ukehi_rules"] == 2 and
            doc["toolchain"]["saniwa_profile"] == native.production.PROFILE_4 and
            doc["stage"] == "S0" and not doc["assumptions"] and
            {k for k,v in doc.items() if isinstance(v,list) and v} ==
            {"entry_points","environment","interfaces","obligations"} and
            doc["summary"] == dict(assumed=0, open=0, proved=total, total=total) and
            all(not o["axioms"] and not o["depends_on"] for o in doc["obligations"]),
            "release metadata")
    statements = [(g["id"], g["statement"]) for g in info["goals"]]
    require([(g["id"], g["digest"], g["class"]) for g in info["goals"]] ==
            [(g["id"], g["goal"], g["class"]) for g in doc["obligations"]], "inventory mismatch")
    count = native.production.check_receipts(doc, dict(definitions=files["definitions.txt"].decode(),
                                            statements=statements), lambda k: files["arith.evidence/"+k])
    require(count == total and len(files) == 10 + total, "incomplete receipt set")
    return dict(archive=archive, core_bytes=len(core), core=doc["core"],
                ofuda_bytes=len(files["arith.ofuda"]), ofuda=tagged("ofuda", files["arith.ofuda"]),
                receipts=count, evidence_bytes=sum(len(v) for k,v in files.items() if k.startswith("arith.evidence/")))


def freeze(tool, destination, pin):
    shutil.copyfile(tool, destination)
    destination.chmod(0o500)
    require(digest(destination.read_bytes()) == pin, "mismatched "+destination.name)
    return destination


def controls(work, tool, source, pkg, env, mutations=MUTATIONS):
    cases = []
    for old, new, goal in mutations:
        require(source.count(old) == 1, "missing control site")
        cases.append((source.replace(old, new), goal))
    return control_cases(work, tool, cases, pkg, env)


def control_cases(work, tool, cases, pkg, env):
    for i, (changed, goal) in enumerate(cases):
        case = work/f"case{i}"
        shutil.copytree(HERE/"fixture", case, ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
        (case/"src/main.mkt").write_bytes(changed)
        (case/"src/main.spec.mkt").write_bytes(b"")
        run = subprocess.run([tool, "--message-format", "json", "build", "--release", "--unreviewed"],
                             env=env, cwd=case, capture_output=True)
        messages = list(map(json.loads,run.stdout.splitlines()))
        errors = [m for m in messages if m["kind"] == "diagnostic" and m["severity"] == "error"]
        require(run.returncode == 1 and [m["code"] for m in errors] == ["K0201", "K0301"] and
                errors[0]["message"].split("`")[1] == goal and not (case/"target/release").exists(),
                "unexpected control result for "+goal)
    damaged = work/"damaged"
    shutil.copytree(pkg/"target/release", damaged)
    bad = sorted((damaged/"arith.evidence").iterdir())[0]
    bad.write_bytes(bad.read_bytes()+b" ")
    run = subprocess.run([tool,"--message-format","json","verify","--unreviewed",
                          damaged/"arith.ofuda",damaged/"arith"], cwd=pkg, env=env, capture_output=True)
    messages = list(map(json.loads,run.stdout.splitlines()))
    require(run.returncode != 0 and [m["code"] for m in messages if m["kind"] == "diagnostic"
                                      and m["severity"] == "error"] == ["O0804"], "altered proof not refused")
    return [goal for _, goal in cases] + ["O0804"]


def produce(work, out, compiler, observer, *, fixture="LoanCounter.mkt", mutations=MUTATIONS):
    tool = freeze(compiler, work/"kamotsu", COMPILER)
    inspect = freeze(observer, work/"observe", OBSERVER)
    env = dict(os.environ, PATH=str(work/"empty"), ELAN_HOME=str(work/"absent"),
               KAMOTSU_EVIDENCE_CACHE="off", KAMOTSU_JOBS="1")
    source = (HERE/fixture).read_bytes()
    (work/"main.mkt").write_bytes(source)
    (work/"main.spec.mkt").write_bytes(b"")
    subprocess.run([inspect, work, work, "--aggregate"], env=env, check=True)
    pkg = native.release(work, tool, source, env)
    release = pkg/"target/release"
    report = controls(work, tool, source, pkg, env, mutations)
    out.mkdir()
    for f in ["main.mkt", "main.spec.mkt", "core.json", "definitions.txt", "inventory.json", "hosts.json"]:
        shutil.copyfile(work/f, out/f)
    for f in ["Kamotsu.lock", "Kamotsu.toml"]:
        shutil.copyfile(pkg/f, out/f)
    for f in ["arith", "arith.ofuda"]:
        shutil.copyfile(release/f, out/f)
    shutil.copytree(release/"arith.evidence", out/"arith.evidence")
    return report


TRACE = "8b82b502f95033a78e5e2fdcb28d56e4848f3b4a107ea31075fe6117e749013d"


CASES = HERE / "loan_cases"


@lru_cache(maxsize=2)
def build_cases(package):
    folder = tempfile.TemporaryDirectory(prefix="s1-" + package + "-")
    subprocess.run(["sh", HERE / package / "build.sh", folder.name], check=True)
    return folder


def observe(mode, *inputs, package="loan_cases"):
    variable = {"loan_cases": "S1_LOAN_DRIVER", "open_cases": "S1_OPEN_DRIVER"}[package]
    driver = os.environ.get(variable) or Path(build_cases(package).name) / ("target/debug/s1_" + package)
    with tempfile.TemporaryDirectory(prefix="s1-inputs-") as tmp:
        args = [driver, mode]
        for i, value in enumerate(inputs):
            if isinstance(value, bytes):
                path = Path(tmp) / str(i)
                path.write_bytes(value)
                args.append(path)
            else:
                args.append(value)
        run = subprocess.run(args, capture_output=True)
    require(run.returncode == 0 and run.stdout, f"{mode} failed: {run.stderr[-1000:]!r}")
    return run.stdout


def check_trace(raw, *, trace=TRACE):
    require(digest(raw) == trace, "unexpected interpreter trace")
    result = json.loads(observe("trace", raw))
    # Keep the terminal summary in execution order. Reports use sorted keys.
    return {name: result[name] for name in ("count", "step", "steps", "checks", "trace")}


def interpreter(work, folder, trace, *, verify=check_trace):
    exe = work/"counter"
    subprocess.run(["sh",HERE.parent/"NativeProof/interpreter_driver.sh",work,
                    HERE/"loan_counter.rs",exe],cwd=ROOT,check=True)
    raw = subprocess.check_output([exe,folder/"core.json"])
    report = verify(raw)
    if trace:
        with trace.open("xb") as f:
            f.write(raw)
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder", type=Path)
    p.add_argument("--kamotsu", type=Path)
    p.add_argument("--observer", type=Path)
    p.add_argument("--interpreter", action="store_true")
    p.add_argument("--report", type=Path)
    p.add_argument("--trace", type=Path, help="write fresh Rust executions, or validate archived ones")
    args = p.parse_args()
    require(bool(args.kamotsu) == bool(args.observer), "supply both local release tools")
    result = {}
    with tempfile.TemporaryDirectory(prefix="loan-counter-") as tmp:
        work = Path(tmp).resolve()
        folder = args.folder.resolve()
        if args.kamotsu:
            result["refused"] = produce(work, folder, args.kamotsu, args.observer)
        result["identity"] = validate(folder)
        if args.interpreter:
            result["interpreter"] = interpreter(work, folder, args.trace)
        elif args.trace:
            result["interpreter"] = check_trace(args.trace.read_bytes())
    report = json.dumps(result, sort_keys=True, indent=2)+"\n"
    if args.report:
        args.report.write_text(report)
    print(report,end="")


if __name__ == "__main__":
    main()
