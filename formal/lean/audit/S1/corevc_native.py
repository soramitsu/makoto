"""Derive every ranked-call Core VC from direct native receipt bytes in Lean."""
import argparse
from functools import lru_cache
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import core_vc
import production

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "NativeProof"))
try:
    import mixed_receipt as mixed
    import receipt_identity as identity
finally:
    sys.path.pop(0)

# The archived receipt assemblers import the namespace and list spelling.
ARR = mixed.dag.arr
NS = "Makoto.S1.CoreVC.Native"
CALLS = core_vc.CoreAudit("calls")
RENDER = HERE / "render"
SHORT_AUDIT = (RENDER / "templates/direct/Audit.lean.in").read_text(encoding="utf-8")


@lru_cache(maxsize=1)
def templates():
    return {p.name.removesuffix(".lean.in"): p.read_text(encoding="utf-8")
            for p in (RENDER / "templates/direct").glob("*.lean.in") if p.name != "Audit.lean.in"}


def direct(mode, source=b"", **options):
    """Publish only a complete, accepted native rendering."""
    packet = dict(mode=mode, **options)
    if mode in ("complete", "split", "distance", "unit", "kernel"):
        packet["templates"] = templates()
    with tempfile.TemporaryDirectory(prefix="s1-direct-") as tmp:
        try:
            return production.render_run(Path(tmp), core_vc.flow_terms.compiler, "--direct",
                                         production.canonical(packet), source).decode()
        except subprocess.CalledProcessError as exc:
            raise ValueError(f"invalid direct receipt {mode}") from exc


def kernel_module(kernel, base):
    mixed.core.check_core_pin(identity.canonical(kernel))
    bodies, ids = mixed.core.declaration(kernel["fns"])
    return direct("kernel", (mixed.CORE_HEADER + bodies).encode(), ids=ids, base=base)


def observed(trace, g, ofuda, row, data):
    binding = {"base": ofuda["base"], "goal": g["digest"], "id": g["id"]}
    cert = dict(binding, profile=identity.PROFILE_4, translation="direct", weights=trace["weights"])
    # The historical trace's expected.profile is hard-coded to /3. Only the
    # real release profile and decoded bytes are authoritative for this field.
    if (row["goal"] != g["digest"] or row["id"] != g["id"] or row["class"] != g["class"]
            or row["evidence"] != identity.tagged("evidence", data) or row["status"] != "proved"
            or any(trace["expected"][k] != v for k, v in binding.items())
            or trace["statement"] != g["statement"] or trace["definitions"] != production.DEFINITIONS
            or trace["id"] != g["id"] or trace["digest"] != g["digest"]
            or trace["selector"] != "direct" or identity.canonical(cert) != data):
        raise ValueError("wrong source binding, direct selector or canonical certificate")
    source = trace["mixedSource"]
    parsed = mixed.mixed_statement.render(source, trace["goal"], g["statement"])
    dag, = trace["dags"]
    if (source["spellings"] != g["binders"] or [k for _, k in source["binders"]] != g["carriers"]
            or dag["goal"] != trace["goal"] or dag["branches"] != trace["branches"]
            or dag["included"] != [True] * len(g["hyps"])):
        raise ValueError("changed declaration, premise order or matrix output")
    matrices = [[[mixed.dag.integer(x) for x in row] for row in m] for m in trace["branches"]]
    for m, ws, call in zip(matrices, cert["weights"], trace["calls"], strict=True):
        sent, _ = mixed.core.matrix(m, ws)
        if sent != call or len(m) != len(ws):
            raise ValueError("released row or weight order differs from the embedded call")
    return parsed, matrices


def limits(t, *, joins=False):
    return tuple(json.loads(direct("limits", branches=t["branches"], weights=t["weights"], joins=joins)))


def unit(i, t, g, data, parsed, matrices, *, stop_first=True, joins=False):
    """Pass the independently parsed Ukehi terms and the exact receipt bytes."""
    return direct("unit", data, index=i, goal=g, binders=t["mixedSource"]["binders"],
                  premises=[h.lean for h in parsed.premises], conclusion=parsed.claim.lean,
                  branches=matrices, weights=t["weights"], stop_first=stop_first, joins=joins)


# Small complete table for the expensive Core interpreter replay. It has
# both branch orders, a nested call, a signed cast and a postcondition.
MINIMUM = b"""fn minimum(x: i8, y: i8) -> i16 {
    let mut d: i16 = 0;
    if x < y {
        d = lower(x, y);
    } else {
        d = lower(y, x);
    }
    d
}

fn widen(x: i8) -> i16
    ensures result as int == x as int
{
    x as i16
}

fn lower(x: i8, y: i8) -> i16
    requires x as int <= y as int
{
    widen(x)
}

fn main() {}
"""
PIN = "sha256:b5fcc4a83b37b1a00ccb3521dbd5fbe84b9893bcd11d047dd7e82b088c0ed8cc"


def complete(n):
    return direct("complete", program="calls", count=n)


def generate_flow(work, tool, harness, program):
    audit = core_vc.CoreAudit(program)
    primary = audit.fixture["main"]
    n = json.loads(audit.render("plan"))["count"]
    example = HERE / (audit.fixture["module"] + "Example.lean")
    return generate_table(work, tool, harness, audit.source.read_bytes(), n,
                          lambda raw, info: audit.witness(primary, raw, info),
                          lambda count: direct("complete", example.read_bytes(), program=program, count=count))


def split(work, i):
    """Separate graph regeneration and wire reduction for bounded Lean memory."""
    path = work / f"CoreVCNativeGoal{i}.lean"
    trace = json.loads((work / f"trace{i}.json").read_bytes())
    inputs, checked = json.loads(direct("split", path.read_bytes(), row=i,
                                       branches=trace["branches"], weights=trace["weights"], joins=False))
    (work / f"CoreVCNativeInputs{i}.lean").write_text(inputs, encoding="utf-8")
    path.write_text(checked, encoding="utf-8")


def release(work, tool, source, env):
    prior = None
    for mode in ("ordinary", "locked"):
        pkg = work / mode
        shutil.copytree(HERE / "fixture", pkg, ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
        (pkg / "src/main.mkt").write_bytes(source)
        (pkg / "src/main.spec.mkt").write_bytes(b"")
        args = [tool, "build", "--release", "--unreviewed"]
        if prior is not None:
            (pkg / "Kamotsu.lock").write_bytes(prior["Kamotsu.lock"])
            args.append("--locked")
        subprocess.run(args, env=env, cwd=pkg, check=True)
        root = pkg / "target/release"
        subprocess.run([tool, "verify", "--unreviewed", root / "arith.ofuda", root / "arith"],
                       env=env, cwd=pkg, check=True)
        snapshot = production.snapshot(pkg, root)
        if prior is not None and snapshot != prior:
            raise ValueError("locked build changed lock, image, Ofuda or witness bytes")
        prior = snapshot
    print("Ordinary and locked releases verified and identical.", flush=True)
    return work / "locked"


def generate(work, tool, harness, full):
    source = CALLS.source.read_bytes() if full else MINIMUM
    n = 8 if full else 4
    def sample(raw, info):
        return CALLS.witness("Distance", raw, info).replace(
            CALLS.scope + ".Distance", CALLS.scope + ".Sample")

    return generate_table(work, tool, harness, source, n, sample, complete,
                          pin=None if full else PIN, stop_first=True)


def generate_table(work, tool, harness, source, n, witness, example, *, pin=None, stop_first=False):
    """Bind a table-specific Core proof to the actual production release in order."""
    observer = production.observer(work, HERE / "production.rs", False,
                                   extra_crates=("makoto_core", "serde_json"))
    raw, info = production.observe(observer, work, source, b"", flow=True, flow_count=n)
    if pin is not None and info["core"] != pin:
        raise ValueError("unexpected small-table Core bytes")
    print(f'Projected {len(raw)} Core bytes {info["core"]}', flush=True)
    native = dict(os.environ, PATH=str(work / "empty"), ELAN_HOME=str(work / "absent"),
                  KAMOTSU_EVIDENCE_CACHE="off", KAMOTSU_JOBS="1")
    pkg = release(work, tool, source, native)
    archive = pkg / "target/release/arith.ofuda"
    bundle = archive.with_suffix(".evidence")
    ofuda = json.loads(archive.read_bytes())
    inventory = {"definitions": production.DEFINITIONS,
                 "statements": [(g["id"], g["statement"]) for g in info["goals"]]}
    count = identity.check(ofuda, inventory, lambda key: (bundle / key).read_bytes())
    if (count != n or ofuda["core"] != identity.tagged("core", raw)
            or ofuda["toolchain"]["saniwa_profile"] != identity.PROFILE_4
            or ofuda["assumptions"] or any(r["axioms"] or r["depends_on"] for r in ofuda["obligations"])
            or ofuda["summary"] != {"assumed": 0, "open": 0, "proved": n, "total": n}):
        raise ValueError("wrong program, profile, assumptions or obligation status")
    observation = witness(raw, info)
    (work / "CoreVCNativeObserved.lean").write_text(observation)
    kernel = None
    totals = [0, 0, 0]
    for i, (g, row) in enumerate(zip(info["goals"], ofuda["obligations"], strict=True)):
        evidence = bundle / identity.file_key(row["evidence"])
        data = evidence.read_bytes()
        trace = work / f"trace{i}.json"
        env = dict(native, MAKOTO_AUDIT_PACKAGE=str(pkg), MAKOTO_AUDIT_GOAL=g["id"],
                   MAKOTO_AUDIT_EVIDENCE=str(evidence), MAKOTO_AUDIT_TRACE=str(trace))
        subprocess.run([harness, "--ignored", "--exact", mixed.dag.TEST], cwd=work, env=env, check=True)
        t = json.loads(trace.read_bytes())
        parsed, matrices = observed(t, g, ofuda, row, data)
        if kernel is None:
            kernel = t["kernel"]
            (work / "CoreVCNativeKernel.lean").write_text(kernel_module(kernel, ofuda["base"]))
        if t["kernel"] != kernel:
            raise ValueError("different embedded kernels")
        (work / f"CoreVCNativeGoal{i}.lean").write_text(
            unit(i, t, g, data, parsed, matrices, stop_first=stop_first))
        totals[0] += len(g["hyps"])
        totals[1] += len(matrices)
        totals[2] += sum(map(len, matrices))
        print(f'{g["id"]} {len(data)} bytes {row["evidence"]}', flush=True)
    (work / "CoreVCNativeExample.lean").write_text(example(n))
    print(f"{n} goals, {totals[0]} premises, {totals[1]} branches, {totals[2]} rows.", flush=True)
    return n


def modules(work, names):
    """Return a postorder of imports from the S1 and native proof source trees."""
    seen = set()

    def collect(name):
        if name in seen or name.split(".")[0] in {"Std", "Init", "Lean"}:
            return
        seen.add(name)
        rel = name.replace(".", "/") + ".lean"
        dest = work / rel
        if not dest.exists():
            source = core_vc.check.SUPPORT.get(name)
            if not source:
                source = (core_vc.check.LEAN if "." in name else HERE) / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, dest)
        for line in dest.read_text().splitlines():
            if line.startswith("import "):
                for dep in line.split()[1:]:
                    yield from collect(dep)
        yield name, rel

    for name in names:
        yield from collect(name)


def replay(work, prior, megabytes=None):
    # Every receipt-dependent module is rebuilt. For short proofs a cache
    # from the small table can lack a dependency, but pairs must be complete.
    env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="1")
    lean = ["lean", "-j1", "-s", "131072"]
    roots = ["CoreVCNativeExample"]
    if megabytes:
        lean.append(f"-M{megabytes}")
        roots.insert(0, "CoreVCNativeShortControls")
    lean.append("-DwarningAsError=true")
    rebuilt = reused = 0
    for name, rel in modules(work, roots):
        obj = rel.removesuffix(".lean") + ".olean"
        if (prior and not name.startswith("CoreVCNative")
                and (not megabytes or (prior / rel).exists() or (prior / obj).exists())):
            if (not (prior / rel).is_file() or not (prior / obj).is_file()
                    or (prior / rel).read_bytes() != (work / rel).read_bytes()):
                raise ValueError("missing or changed prerequisite " + name)
            shutil.copyfile(prior / obj, work / obj)
            reused += 1
            continue
        print("Checking " + name, flush=True)
        subprocess.run([*lean, "-o", obj, rel], cwd=work, env=env, check=True)
        subprocess.run(["leanchecker", name], cwd=work, env=env, check=True)
        if megabytes and name == "CoreVCNativeShortControls":
            subprocess.run([*lean, "--stdin"], input=SHORT_AUDIT, text=True, cwd=work, env=env, check=True)
        rebuilt += 1
    print(f"Kernel-rechecked {rebuilt} modules, reused {reused} prerequisite modules.", flush=True)


def distance_proof():
    return direct("distance", (HERE / "CoreVCCallExample.lean").read_bytes())


def inventory(folder, prior, distance=False):
    # Only use generated sources from a previously checked local run.
    expected = json.loads((RENDER / "fixtures/direct.json").read_bytes())
    audited = {item["module"] for item in expected}
    if prior:
        for pattern in ("CoreVCNativeKernel", "CoreVCNativeObserved",
                        "CoreVCNativeInputs[0-9]*", "CoreVCNativeGoal[0-9]*", "CoreVCNativeExample"):
            for p in prior.glob(pattern + ".lean"):
                shutil.copyfile(p, folder / p.name)
    roots = ["CoreVCNativeInventoryExample" if prior else "CoreVCNativeInventory", "CoreVCNativeOrdered"]
    if distance:
        if not prior or (prior / "main.mkt").read_bytes() != CALLS.source.read_bytes():
            raise ValueError("expected the checked Distance release")
        (folder / "CoreVCNativeDistance.lean").write_text(distance_proof(), encoding="utf-8")
        roots.append("CoreVCNativeDistance")
    env = dict(os.environ, LEAN_PATH=str(folder), LEAN_NUM_THREADS="1")
    reports, sources, reused = {}, {}, []
    for name, rel in modules(folder, roots):
        obj = rel.removesuffix(".lean") + ".olean"
        raw = (folder / rel).read_bytes()
        sources[rel] = sha256(raw).hexdigest()
        if prior and name not in roots and name not in audited and (prior / obj).is_file():
            if (prior / rel).read_bytes() != raw:
                raise ValueError("unmatched cache source " + name)
            shutil.copyfile(prior / obj, folder / obj)
            reused.append(name)
            continue
        print("Checking", name, flush=True)
        output = ""
        for cmd in (["lean", "-j1", "-s", "131072", "-DwarningAsError=true", "-o", obj, rel],
                    ["leanchecker", name]):
            p = subprocess.run(cmd, env=env, cwd=folder, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True)
            if p.returncode:
                raise ValueError(f"failed {name}\n{p.stdout[-1800:]}")
            output += p.stdout
        if name in audited:
            reports[name] = output.splitlines()
    direct("inventory", reports=reports, checked=bool(prior), distance=distance, expected=expected)
    return {"reports": reports, "reused": reused, "sources": sources}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--program", choices=("distance", "loop", "rec"), help="use short wire replay")
    mode.add_argument("--inventory", action="store_true", help="audit the ordered receipt inventory")
    parser.add_argument("--kamotsu", type=Path)
    parser.add_argument("--harness", type=Path, help="matching kamotsu library test executable")
    parser.add_argument("--output", type=Path, help="new directory for inputs and checked modules")
    parser.add_argument("--reuse-imports", type=Path, help="prechecked imports with adjacent matching sources")
    parser.add_argument("--distance", action="store_true", help="larger eight-goal call table (resource intensive)")
    parser.add_argument("--lean-mb", type=int, help="per-process memory limit for short replay, default 6500 MB")
    parser.add_argument("--checked", type=Path, help="trusted local proof output for inventory controls")
    parser.add_argument("--report", type=Path, help="new path for the inventory report")
    args = parser.parse_args()
    if args.inventory:
        if args.harness or args.output or args.reuse_imports or args.lean_mb is not None:
            parser.error("release options are unavailable with --inventory")
    elif args.checked or args.report:
        parser.error("--checked and --report require --inventory")
    elif args.kamotsu is None or args.harness is None:
        parser.error("release checks require --kamotsu and --harness")
    if args.program and args.distance:
        parser.error("select either --program or --distance")
    if args.lean_mb is not None and (not args.program or args.lean_mb <= 0):
        parser.error("--lean-mb requires --program and a positive budget")
    core_vc.flow_terms.compiler = args.kamotsu.resolve(strict=True) if args.kamotsu else None
    if core_vc.flow_terms.compiler is not None:
        os.environ.setdefault("KAMOTSU", str(core_vc.flow_terms.compiler))
    version = (core_vc.check.LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    if not subprocess.check_output(["lean", "--version"], text=True).startswith(f"Lean (version {version},"):
        raise SystemExit(f"expected Lean {version}")
    if args.inventory:
        with tempfile.TemporaryDirectory(prefix="inventory-s1-") as tmp:
            prior = args.checked.resolve(strict=True) if args.checked else None
            info = inventory(Path(tmp).resolve(), prior, args.distance)
        count = sum(map(len, info["reports"].values()))
        print("Checked", count, "conclusions with", len(info["reused"]), "trusted local imports.")
        if args.report:
            with args.report.open("x") as f:
                json.dump(info, f, indent=2, sort_keys=True)
                f.write("\n")
        return
    with tempfile.TemporaryDirectory(prefix="corevc-native-") as tmp:
        frozen = []
        for source, name in ((args.kamotsu, "kamotsu"), (args.harness, "test-harness")):
            p = Path(tmp).resolve() / name
            shutil.copyfile(source.resolve(strict=True), p)
            p.chmod(0o555)
            digest = sha256(p.read_bytes()).hexdigest()
            print(f"Frozen {name} sha256 {digest}", flush=True)
            frozen.append((p, digest))
        work = (args.output or Path(tmp) / "run").resolve()
        work.mkdir()
        if args.program in ("loop", "rec"):
            count = generate_flow(work, frozen[0][0], frozen[1][0], args.program)
            result = core_vc.CoreAudit(args.program).fixture["main"] + ".all_inputs"
        else:
            count = generate(work, frozen[0][0], frozen[1][0], args.distance or args.program == "distance")
            result = "Calls.Checked"
        if any(sha256(p.read_bytes()).hexdigest() != prior for p, prior in frozen):
            raise ValueError("compiler or observer changed")
        if args.program:
            for i in range(count):
                split(work, i)
        prior = args.reuse_imports.resolve(strict=True) if args.reuse_imports else None
        replay(work, prior, (args.lean_mb or 6500) if args.program else None)
        print(f"Derived {result} from the Core bytes and {count} direct native receipts.", flush=True)


if __name__ == "__main__":
    main()
