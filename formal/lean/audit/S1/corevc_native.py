"""Derive every ranked-call Core VC from direct native receipt bytes in Lean."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import core_vc
import core_vc_calls
import production

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "NativeProof"))
try:
    import mixed_receipt as mixed
    import receipt_identity as identity
finally:
    sys.path.pop(0)

ARR = mixed.dag.arr
NS = "Makoto.S1.CoreVC.Native"


def derivation(t, carriers):
    """Propose constructor applications. Lean checks both trees at every node."""
    match t:
        case ["var", int(i)] if 0 <= i < len(carriers):
            bit = carriers[i] == "Bool"
            return ("(.bit rfl)" if bit else "(.number rfl)", bit)
        case ["int", str()]:
            return "(.int (by decide))", False
        case ["bool", bool()]:
            return ".bool", True
        case ["truth", bool()]:
            return ".truth", False
        case ["decide" | "neg" as op, arg]:
            operand, _ = derivation(arg, carriers)
            return (f"(.toBit {operand})", True) if op == "decide" else (f"(.neg {operand})", False)
        case [op, a, b] if op in {"le", "lt", "gt", "ge", "eq", "ne", "add", "sub", "mul",
                                  "and", "or", "imp", "iff"}:
            left, boolean = derivation(a, carriers)
            right, _ = derivation(b, carriers)
            if op in ("eq", "ne") and boolean:
                op += "Bit"
            return f"(.{op} {left} {right})", False
    raise ValueError(f"unsupported S1 constructor {t!r}")


def chain(nodes):
    tail = ".nil"
    for node in reversed(nodes):
        tail = f"(.cons {node} {tail})"
    return tail


def kernel_module(kernel, base):
    mixed.core.check_core_pin(identity.canonical(kernel))
    bodies, ids = mixed.core.declaration(kernel["fns"])
    actual = (f'⟨actual,{ids["contradiction"]},{ids["add_at"]},{ids["add_product"]},'
              f'{ids["greater"]},rfl,rfl,rfl,rfl⟩')
    return "import CoreVCNativeReplay\n" + mixed.CORE_HEADER + bodies + f"""
namespace {NS}.Example
def kernel : DirectAffineGoal.Kernel := {actual}
def base : EvidenceReplay.Bytes := {mixed.digest(base)}
end {NS}.Example
"""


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
    matrices = t["branches"]
    width = len(matrices[0][0]) - 1
    # Scheduler observation fuel is separate from the Core
    # checker. A larger input can need more than 256 gate transitions.
    fuel = 1024 if sum(map(len, matrices)) > 128 or (joins and len(matrices) > 2) else 256
    # Size the sufficient short-path bound for every selected row.
    # Lean checks the actual executable and budget against regenerated data.
    selected = max(sum(w != 0 for w in ws) for ws in t["weights"])
    budget = 4096 if (width + 1) * (37 * selected + 27) + 23 <= 4096 else 8192
    return fuel, budget


def unit(i, t, g, data, parsed, matrices, *, stop_first=True, joins=False):
    ds = ARR(f"({mixed.core.natural(j)},.{k.lower()})" for j, k in t["mixedSource"]["binders"])
    premises = ARR(h.lean for h in parsed.premises)
    width = len(matrices[0][0]) - 1
    rows = ARR(ARR("Prefix.rowOf " + ARR(map(str, row)) for row in m) for m in matrices)
    weights = ARR(ARR(map(str, ws)) for ws in t["weights"])
    hyps = chain([derivation(h, g["carriers"])[0] for h in g["hyps"]])
    claim = derivation(g["claim"], g["carriers"])[0]
    # Premature stopping is admissible only when all the actual prefix
    # matrices refute. The hint only chooses where to stop.
    fuel, budget = limits(t, joins=joins)
    stop = "fun _ => false"
    # Lexicographic descent can end in a contradiction before the
    # scheduler splits the disjunction. A single observed prefix gives a
    # candidate stopping length. Regeneration below must match every row.
    if len(matrices) == 1 and ((stop_first and i == 0) or g["claim"][0] == "or"):
        stop = f"fun ms => ms.length == {len(matrices[0])}"
    return f"""import CoreVCNativeKernel
namespace {NS}.Example.Goal{i}
open Bridge NativeProof EvidenceReplay
set_option maxRecDepth 131072
set_option maxHeartbeats 60000000
def goal : Goal := {core_vc.goal(g)}
def ds : List MixedDeclarations.Decl := {ds}
def ctx : Context := ⟨goal.binders,ds,rfl,rfl⟩
def ps : List RawGround.Raw := {premises}
def claim : RawGround.Raw := {parsed.claim.lean}
def rows : Branches := {rows}
def hints : Scheduler.Hints := ⟨{stop},fun _ _ => false,fun _ => false⟩
def input : Input := ⟨ctx,ps,claim,32,hints,{fuel},{budget}⟩
def receipt : Receipt := ⟨{mixed.digest(g['digest'])},{ARR(map(str, data))}⟩
def e := receipt.expected base goal
def ws : List Weights := {weights}

theorem linked : Link ctx 32 .formula goal.claim claim := {claim}
theorem ordered : Each (Link ctx 32 .formula) goal.hyps ps := {hyps}
theorem visits : MixedVisitLimits.eligible claim ps = true := by
  simp only [MixedVisitLimits.eligible,MixedVisitLimits.trace,claim,ps,List.flatMap_cons,List.flatMap_nil,
    MixedVisitLimits.hypothesis_root,MixedVisitLimits.term]
  decide +kernel

theorem regenerated : pack (MixedGoal.prepareSource ds claim ps 32 .disabled hints {fuel}) =
    pack (some ({width},rows)) := by
  rw [prepared _ _ _ _ _ _ visits]
  decide +kernel

theorem decoded : EvidenceRead.read receipt.bytes = some (direct e ws) :=
  EvidenceRoundtrip.read_canonical _ _ rfl rfl (by decide +kernel)
theorem routed : original receipt.bytes = some (direct e ws) := by
  unfold original
  rw [decoded]
  rfl

theorem accepted : replay kernel base goal receipt input = some () := by
  change MixedReceipt.replayPrepared (MixedGoal.prepareSource ds claim ps 32 .disabled hints {fuel})
    kernel {budget} original e receipt.bytes = some ()
  rw [replay_rows routed regenerated]
  unfold MixedReceipt.replayPrepared accept
  rw [routed]
  decide +kernel

theorem certified : Certified kernel base goal receipt :=
  ⟨input,rfl,linked,ordered,accepted⟩
theorem wrongId : MixedReceipt.replayPrepared (some ({width},rows)) kernel {budget} original
    {{e with id := e.id ++ ".changed"}} receipt.bytes = none := by
  unfold MixedReceipt.replayPrepared accept
  rw [routed]
  decide +kernel

run_cmd checkNativeProofAxioms `{NS}.Example.Goal{i}.certified
run_cmd checkNativeProofAxioms `{NS}.Example.Goal{i}.wrongId
end {NS}.Example.Goal{i}
"""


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
    imports = "".join(f"import CoreVCNativeGoal{i}\n" for i in range(n))
    receipts = ARR(f"Goal{i}.receipt" for i in range(n))
    proof = chain([f"Goal{i}.certified" for i in range(n)])
    return imports + f"""import CoreVCNativeObserved
namespace {NS}.Example
open Bridge Calls Calls.Sample Windows
set_option maxRecDepth 131072
set_option maxHeartbeats 60000000
def receipts : List Receipt := {receipts}
theorem checked_all : Each (Certified kernel base) observed.goals receipts := {proof}
theorem valid : Valid observed.goals := all_valid checked_all
theorem checked : ∀ q, CoreBytes.Projected raw Schema.decode q → Calls.Checked q ranks 32 :=
  calls_from_bytes projected matched checked_all

theorem incomplete : ¬ Each (Certified kernel base) observed.goals receipts.tail :=
  missing (by decide +kernel)

def reversed : Goal := {{Goal0.goal with claim := .le (.var 1) (.var 0)}}
theorem reversed_false : ¬ reversed.valid := by
  intro ok
  have bad := ok (fun i => if i = 1 ∨ i = 3 then 1 else 0)
  simp [reversed,Goal0.goal,Fits,FitsAt,Holds,Term.holds,Term.val] at bad

theorem rejected : ¬ Certified kernel base reversed Goal0.receipt := false_goal reversed_false
theorem changedBytes : replay kernel base Goal0.goal
    {{Goal0.receipt with bytes := Goal0.receipt.bytes ++ [32]}} Goal0.input = none := trailing _

#print axioms checked
{''.join('run_cmd checkNativeProofAxioms `' + NS + '.' + key + chr(10) for key in (
    'Link.aligned', 'Link.proposition', 'Certified.valid', 'Certified.identity', 'all_valid', 'from_bytes',
    'calls_from_bytes', 'replay_rows', 'prepared', 'Example.checked_all', 'Example.valid', 'Example.checked',
    'Example.incomplete', 'Example.reversed_false', 'Example.rejected', 'Example.changedBytes'))}
end {NS}.Example
"""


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
    source = core_vc_calls.SOURCE.read_bytes() if full else MINIMUM
    n = 8 if full else 4
    def sample(raw, info):
        return core_vc_calls.witness("Distance", raw, info).replace(
            core_vc_calls.BASE + ".Distance", core_vc_calls.BASE + ".Sample")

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


def replay(work, prior):
    # Use only the dependency closure present in this fresh directory.
    # Optionally reuse private prebuilt dependencies with identical sources.
    # Every bridge module and observation is always compiled and rechecked.
    env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="1")
    rebuilt = reused = 0
    for name, rel in modules(work, ["CoreVCNativeExample"]):
        olean = rel.removesuffix(".lean") + ".olean"
        if prior and not name.startswith("CoreVCNative"):
            if ((prior / rel).read_bytes() != (work / rel).read_bytes()
                    or not (prior / olean).is_file()):
                raise ValueError("missing or changed prerequisite " + name)
            shutil.copyfile(prior / olean, work / olean)
            reused += 1
        else:
            print("Checking " + name, flush=True)
            subprocess.run(["lean", "-j1", "-s", "131072", "-DwarningAsError=true",
                            "-o", olean, rel], cwd=work, env=env, check=True)
            subprocess.run(["leanchecker", name], cwd=work, env=env, check=True)
            rebuilt += 1
    print(f"Kernel-rechecked {rebuilt} modules, reused {reused} prerequisite modules.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", required=True, type=Path)
    parser.add_argument("--harness", required=True, type=Path, help="matching kamotsu library test executable")
    parser.add_argument("--output", type=Path, help="new directory for inputs and checked modules")
    parser.add_argument("--reuse-imports", type=Path, help="prechecked imports with adjacent matching sources")
    parser.add_argument("--distance", action="store_true", help="larger eight-goal call table (resource intensive)")
    args = parser.parse_args()
    version = (core_vc.check.LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    if not subprocess.check_output(["lean", "--version"], text=True).startswith(f"Lean (version {version},"):
        raise SystemExit(f"expected Lean {version}")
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
        count = generate(work, frozen[0][0], frozen[1][0], args.distance)
        if any(sha256(p.read_bytes()).hexdigest() != prior for p, prior in frozen):
            raise ValueError("compiler or observer changed")
        replay(work, args.reuse_imports.resolve(strict=True) if args.reuse_imports else None)
        print(f"Derived Calls.Checked from the Core bytes and {count} direct native receipts.", flush=True)


if __name__ == "__main__":
    main()
