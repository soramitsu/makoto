"""Reproduce structured unit entry proofs and executable controls."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import core_vc
import corevc_automatic as auto
import corevc_identity as identity
import corevc_mixed as mixed
import corevc_native as base
import corevc_native_short as short
import corevc_verified as verified

HERE = Path(__file__).resolve().parent
NS = base.NS + ".Example.StructuredRun"
THEOREMS = ("Branch", "Loop")
SAMPLES = {"Branch": 4, "Loop": 6, "Join": 3, "First": 4, "Math": 4, "Else": 4}
# The kernel checks every word of each suggested SHA-256 state by reduction.
MID = {
    "Branch": [1263789465, 3110547949, 2373423975, 1696028235, 1716361967, 366220600, 4045102385, 1632351753],
    "Loop": [2160664963, 369462322, 110480738, 3914295347, 1782423361, 2768222265, 1747102464, 880397239],
}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def receipts(folder, out):
    """Observer traces supply intermediate computations checked by Lean."""
    info = json.loads((folder / "inventory.json").read_bytes())
    doc = json.loads((folder / "arith.ofuda").read_bytes())
    totals = []
    common = None
    for i, (goal, row) in enumerate(zip(info["goals"], doc["obligations"], strict=True)):
        payload = (folder / "arith.evidence" / base.identity.file_key(row["evidence"])).read_bytes()
        trace = f"trace{i}.json"
        raw = (folder / trace).read_bytes()
        (out / trace).write_bytes(raw)
        t = json.loads(raw)
        parsed, matrices = base.observed(t, goal, doc, row, payload)
        totals.append((len(payload), len(matrices), sum(map(len, matrices))))
        kernel = base.kernel_module(t["kernel"], doc["base"])
        if common is None:
            common = kernel
            (out / "CoreVCNativeKernel.lean").write_text(kernel)
        require(common == kernel, "unequal arithmetic kernels")
        text = base.unit(i, t, goal, payload, parsed, matrices, stop_first=False, joins=True)
        (out / f"CoreVCNativeGoal{i}.lean").write_text(text)
        short.split(out, i)
        (out / f"CoreVCStructuredStep{i}.lean").write_text(f"""import CoreVCNativeGoal{i}
import CoreVCMixedReceipt
namespace {base.NS}.Example.Verified
open Bridge Verify NativeProof EvidenceReplay Windows
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000
{auto.candidate(i, goal, t, joins=True)}
#print axioms Automatic{i}.selected
#print axioms Automatic{i}.accepted
end {base.NS}.Example.Verified
""")
    return [sum(xs) for xs in zip(*totals)]


def packet(folder):
    raw = (folder / "core.json").read_bytes()
    ledger = (folder / "arith.ofuda").read_bytes()
    doc = json.loads(ledger)
    info = json.loads((folder / "inventory.json").read_bytes())
    quote, digest = verified.flow_terms.quote, base.mixed.digest
    keys, rows, data = {}, [], []
    for i, (g, row) in enumerate(zip(info["goals"], doc["obligations"], strict=True)):
        key = base.identity.file_key(row["evidence"])
        evidence = (folder / "arith.evidence" / key).read_bytes()
        data.append(f"def Goal{i}.goal : Goal := {core_vc.goal(g)}")
        data.append(f"def proof{i} : Receipt := {verified.receipt(evidence, row['goal'])}")
        keys[key] = i
        rows.append(f'⟨{quote(row["id"])},{quote(row["class"])},proof{i}.digest,{quote(key)}⟩')
    files = base.ARR(f"({quote(key)},proof{keys[key]}.bytes)" for key in sorted(keys))
    values = base.ARR(f"proof{i}" for i in range(len(rows)))
    return f"""import CoreVCStructuredReceipt
import CoreVCNativeKernel

namespace {NS}
open Bridge Verify NativeProof EvidenceReplay Windows SHA256
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

def octets : List UInt8 := {verified.chunks(raw)}
def raw : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def json : CoreJson.J := {base.production.tree(json.loads(raw))}
def prog : Schema.Program := (Schema.decode json).getD ⟨"",[],[],[],[],[],[],[],none⟩
def observed : Inventory := {core_vc.inventory(info)}

theorem packed : packBytes octets = raw := by decide +kernel
theorem encoded : CoreBytes.encode 256 json = some raw := by decide +kernel
theorem parsed : Verify.parse 256 octets = some json := by core_refl
theorem decoded : Schema.decode json = some prog := by core_refl
theorem generated : Structured.regenerate prog = some observed.goals := by core_refl
theorem formatted_ok : formatted observed = true := by decide +kernel

{chr(10).join(data)}
def manifest : List UInt8 := {verified.chunks(ledger)}
def doc : CoreJson.J := {base.production.tree(doc)}
def header : Published.Index := ⟨{digest(doc["core"])},base,{base.ARR(rows)}⟩
def files : Published.Files := {files}
def receipts : List Receipt := {values}
def pkg : Published.Package := ⟨octets,manifest,files⟩

theorem manifest_read : Verify.parse 256 manifest = some doc := by core_refl
theorem manifest_encoded : CoreBytes.encode 256 doc = some (packBytes manifest) := by decide +kernel
theorem named : MixedEntry.mainOnly doc = true := by core_refl
theorem header_read : Published.decode doc = some header := by core_refl
theorem assigned : Published.attach files header.rows = some receipts := by core_refl
theorem exact_names : Published.Aligned files header.rows observed.goals := by decide +kernel
theorem projected : CoreBytes.Projected (packBytes octets) Schema.decode prog :=
  ⟨256,json,by rw [packed,encoded],decoded⟩

#print axioms projected
#print axioms generated
#print axioms assigned
#print axioms exact_names
end {NS}
"""


def tags(folder):
    proofs = identity.binding_proofs((folder / "arith.ofuda").read_bytes(),
        json.loads((folder / "inventory.json").read_bytes()), (folder / "Prelude.lean").read_bytes(),
        MID[folder.name], "formatted_ok")
    return f"""import CoreVCStructuredPacket

namespace {NS}
open Bridge Verify NativeProof EvidenceReplay Windows SHA256
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

{proofs}
theorem identities : Identity.Bound preludeBytes pkg refs header observed.goals :=
  ⟨core_hash,definitions_hash,prelude_hash,all_goals,base_hash,all_files⟩

#print axioms original_text
#print axioms identities
end {NS}
"""


def authenticated(folder):
    count = SAMPLES[folder.name]
    imports = "\n".join(f"import CoreVCStructuredStep{i}" for i in range(count))
    syntax = base.ARR(f"Example.Goal{i}.goal" for i in range(count))
    payloads = base.ARR(f"Example.Goal{i}.receipt" for i in range(count))
    options = base.ARR(f"Automatic{i}.suggestion" for i in range(count))
    steps = ",".join(f"Mixed.plans,Automatic{i}.selected" for i in range(count))
    series = "rfl"
    for i in reversed(range(count)):
        series = f"(Bool.and_eq_true _ _ |>.mpr ⟨Automatic{i}.accepted,{series}⟩)"
    return f"""import CoreVCStructuredTags
{imports}

namespace {NS}
open Bridge Verify NativeProof Windows Verified
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

def plans : List Plan := {options}
theorem inferred : Mixed.plans observed.goals receipts = some plans := by
  change Mixed.plans {syntax} {payloads} = some plans
  rw [{steps},Mixed.plans]
  rfl

theorem replayed : Verify.series kernel base observed.goals receipts plans = true :=
  {series}

theorem accepted : Structured.Replay.check kernel preludeBytes pkg = true := by
  have fmt : formatted (Mixed.inventory observed.goals) = true := by
    have eq : Mixed.inventory observed.goals = observed := by
      unfold Mixed.inventory
      rw [lines_aligned]
      rfl
    rw [eq]
    exact formatted_ok
  have pass : Structured.Replay.inspect kernel preludeBytes pkg = some true := by
    simp only [Structured.Replay.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq]
    have bytes : CoreBytes.encode 256 json = some (packBytes octets) := by rw [packed,encoded]
    exact ⟨doc,manifest_read,header,header_read,refs,labels_read,json,parsed,prog,decoded,
      observed.goals,generated,receipts,assigned,plans,inferred,
      ⟨⟨⟨manifest_encoded,bytes,exact_names,identities⟩,named⟩,fmt⟩,replayed⟩
  rw [Structured.Replay.check,pass]
  rfl

theorem entire : Structured.Complete prog (Mixed.ranks prog) ∧ Structured.Verified prog :=
  (Structured.Replay.total accepted).2 prog projected

#print axioms inferred
#print axioms replayed
#print axioms accepted
#print axioms entire
end {NS}
"""


def compose(root, bundle):
    graph, files = mixed.dependencies(root,
        ["CoreVCMixedStructuredTrace", "CoreVCNativeShortWire", "audit.NativeProof.RuntimeTrace"])
    counts = {}
    for key, bad in zip(THEOREMS, BAD, strict=True):
        folder, dest = bundle / key, root / key
        dest.mkdir()
        counts[key] = receipts(folder, dest)
        for suffix, render in (("Packet", packet), ("Tags", tags), ("Authenticated", authenticated)):
            (dest / ("CoreVCStructured" + suffix + ".lean")).write_text(render(folder))
        (dest / "CoreVCStructuredExample.lean").write_text(concrete(folder))
        (dest / "CoreVCStructuredReject.lean").write_text(negative(bundle / bad))
        for path in sorted(dest.glob("*.lean")):
            files[key, path.stem] = path
        for path in sorted(dest.glob("*.lean")):
            needed = [(key, name) if (key, name) in files else (mixed.COMMON, name)
                      for name in mixed.imports(path.read_text())]
            require(all(k in files for k in needed), "missing Lean input " + path.stem)
            graph.add((key, path.stem), *needed)
    return graph, files, counts


EXPECTED = {
    "Branch": ("[some 9, some 8, some 1, some 8, none]", [9], 5),
    "Loop": ("[some 0, some 0, some 0]", list(range(9, 0, -1)), 5),
}


def concrete(folder):
    slots, args, index = EXPECTED[folder.name]
    calls = base.ARR(f"({index},[{x}],{x-1})" for x in args)
    return f"""import CoreVCStructuredAuthenticated
import CoreVCMixedStructuredTrace

namespace {NS}
open Bridge
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

def caller := (prog.fns[6]?).get (by core_refl)
def code := caller.body.getD []
theorem start : prog.entry = some 6 := by core_refl
theorem at_entry : prog.fns[6]? = some caller := by core_refl
theorem program : caller.body = some code := by core_refl

abbrev Snapshot := List (Option Int) × List (Nat × List Int × Int)
def snapshot (out : State × List Entry.Event) : Snapshot :=
  ((List.range caller.locals.length).map out.1,
    out.2.map fun call => (call.target,call.args,call.value))

def expected : Snapshot := ({slots},{calls})
def observedRun := Structured.record (Calls.Mixed.direct prog 32 12) caller 12 32 code.dropLast (initial [])

theorem measured : observedRun.map snapshot = some expected := by core_refl

theorem concrete :
    ∃ s es, snapshot (s,es) = expected ∧ Structured.Answers prog es ∧
      (∀ t, MixedEntry.Finishes prog caller code t ↔ t = s) ∧
      (∀ t ys, Structured.Trace prog caller code t ys ↔ t = s ∧ ys = es) := by
  obtain ⟨⟨s,es⟩,recorded,done⟩ := Option.map_eq_some_iff.mp measured
  have visit : Structured.Trace prog caller code s es := ⟨32,12,.inr recorded⟩
  obtain ⟨_,_,_,_,answers,_,_,only,unique⟩ := entire.2.2 6 caller code start at_entry program
  obtain ⟨rfl,rfl⟩ := (unique _ _).mp visit
  exact ⟨s,es,done,answers,only,unique⟩

theorem whole : FullTrace.Complete prog := ((FullTrace.whole accepted).2 prog projected).2.2

#print axioms measured
#print axioms concrete
#print axioms whole
end {NS}
"""


BAD = {"FalseCall": ("main::main#s4.precondition.1", [9, 0, 1]),
       "Stall": ("main::main#s1.termination.1", [9, 9, 1, 9])}


def negative(folder):
    name = folder.name
    goal, values = BAD[name]
    raw = (folder / "core.json").read_bytes()
    info = json.loads((folder / "inventory.json").read_bytes())
    [(idx, row)] = [(i, g) for i, g in enumerate(info["goals"]) if g["id"] == goal]
    require(len(values) == len(row["binders"]), "unexpected counterexample")
    return f"""import CoreVCStructuredReceipt

namespace {base.NS}.Structured.{name}
open Bridge Windows NativeProof.CoreJson
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

private def tree : J := {base.production.tree(json.loads(raw))}
def raw : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def prog : Schema.Program := (Schema.decode tree).getD ⟨"",[],[],[],[],[],[],[],none⟩
def observed : Inventory := {core_vc.inventory(info)}
def bad : Goal := {core_vc.goal(row)}

theorem projected : CoreBytes.Projected raw Schema.decode prog :=
  ⟨256,tree,by decide +kernel,by core_refl⟩
theorem generated : Structured.regenerate prog = some observed.goals := by core_refl
theorem formatted_ok : formatted observed = true := by decide +kernel

theorem negative : observed.goals[{idx}]? = some bad ∧
    bad.id = {verified.flow_terms.quote(goal)} ∧ ¬ bad.valid := by
  refine ⟨rfl,rfl,?_⟩
  intro ok
  have witness := ok (fun i => ({values} : List Int)[i]?.getD 0)
  simp [bad,Fits,FitsAt,Holds,Term.holds,Term.val] at witness

theorem invalid : ¬ Valid observed.goals := fun valid =>
  negative.2.2 (valid _ (List.mem_of_getElem? negative.1))

theorem rejected (k : NativeProof.DirectAffineGoal.Kernel)
    (prelude : List UInt8) (x : Published.Package) (same : Verify.packBytes x.core = raw) :
    Replay.check k prelude x = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,_,p,gs,_,_,_,_,_,_,read,goals,_,_,_,_,_,_,_,valid,_⟩ := Replay.sound ok
  rw [same] at read
  cases read.unique projected
  cases Option.some.inj (generated.symm.trans goals)
  exact invalid valid

#print axioms generated
#print axioms invalid
#print axioms rejected
end {base.NS}.Structured.{name}
"""


SHARED = (
    "CoreVCStructuredEntry", "CoreVCStructuredTrace", "CoreVCStructuredCalls", "CoreVCStructuredReceipt",
    "CoreVCMixedTrace", "CoreVCMixedCoverage", "CoreVCMixedStructuredTrace",
)
CONTROL = "CoreVCStructuredExercise.lean"
PIN = "f9190d9f0612d104c82115dab18124afb973c21c15094e2bd6b68007ad78f400"


def read_inputs(bundle):
    records = {}
    for key in (*SAMPLES, *BAD):
        folder = bundle / key
        names = ["main.mkt", "main.spec.mkt", "definitions.txt", "core.json", "inventory.json"]
        core = (folder / "core.json").read_bytes()
        info = json.loads((folder / "inventory.json").read_bytes())
        require(info["core"] == base.identity.tagged("core", core), "different Core")
        require((folder / "main.spec.mkt").read_bytes() == b"", "unexpected specification")
        require((folder / "definitions.txt").read_text() == base.production.DEFINITIONS, "different definitions")
        if key in SAMPLES:
            ledger = (folder / "arith.ofuda").read_bytes()
            doc = json.loads(ledger)
            proof = folder / "arith.evidence"
            inv = dict(definitions=base.production.DEFINITIONS,
                       statements=[(g["id"], g["statement"]) for g in info["goals"]])
            count = base.identity.check(doc, inv, lambda k: (proof / k).read_bytes())
            require(count == SAMPLES[key] == len(list(proof.iterdir())), "different receipt count")
            require(doc["core"] == info["core"] and doc["entry_points"] == ["main::main"] and
                    not doc["assumptions"], "different entry or assumptions")
            names += ["Kamotsu.toml", "Kamotsu.lock", "Prelude.lean", "arith.ofuda", "arith"]
            names += ["arith.evidence/" + base.identity.file_key(row["evidence"])
                      for row in doc["obligations"]]
            if key in THEOREMS:
                names += [f"trace{i}.json" for i in range(count)]
        records[key] = {name: sha256((folder / name).read_bytes()).hexdigest() for name in names}
    return records


TOOLS = {
    "kamotsu": "397fa13b7835d1847ee53d1553a181b15cdf76d772ef35d3f4295d0febeae3c3",
    "observe": "cfd30c1073c8d266aab94b52d31535387f16a8790cc91974e371c0b1ccb2c914",
    "harness": "1220c484d8caa4f12ca9ef2a532d71cf099b7448460c4d3e6f7e9f15138c8cbd",
}


def rebuild(bundle, tools):
    """Run with no Lean on PATH and a separate copy of every native tool."""
    with tempfile.TemporaryDirectory(prefix="structured-build-") as scratch:
        temp = Path(scratch).resolve()
        for name, digest in TOOLS.items():
            path = temp / name
            shutil.copyfile(tools / name, path)
            path.chmod(0o500)
            require(sha256(path.read_bytes()).hexdigest() == digest, "different binary " + name)
        env = dict(os.environ, PATH=str(temp / "empty"), ELAN_HOME=str(temp / "absent"),
                   KAMOTSU_EVIDENCE_CACHE="off", KAMOTSU_JOBS="1")
        for key in (*SAMPLES, *BAD):
            archive, work = bundle / key, temp / key
            work.mkdir()
            source = (archive / "main.mkt").read_bytes()
            count = len(json.loads((archive / "inventory.json").read_bytes())["goals"])
            _, info = base.production.observe(temp / "observe", work, source, b"", flow=True, flow_count=count)
            for file in ("core.json", "definitions.txt", "inventory.json"):
                require((work / file).read_bytes() == (archive / file).read_bytes(), "different " + file)
            if key in BAD:
                pkg = work / "invalid"
                shutil.copytree(base.HERE / "fixture", pkg, ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
                for file in ("main.mkt", "main.spec.mkt"):
                    shutil.copyfile(work / file, pkg / "src" / file)
                outcome = subprocess.run([temp / "kamotsu", "--message-format", "json",
                    "build", "--release", "--unreviewed"], cwd=pkg, env=env, text=True,
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                errors = [json.loads(line) for line in outcome.stdout.splitlines() if line.startswith("{")]
                open_rows = [row["message"].split("`")[1] for row in errors
                             if row.get("kind") == "diagnostic" and row.get("code") == "K0201"]
                require(outcome.returncode != 0 and open_rows == [BAD[key][0]]
                        and not (pkg / "target/release").exists(), "different rejection " + key)
                print(key, "refused", open_rows[0], flush=True)
                continue
            pkg = base.release(work, temp / "kamotsu", source, env)
            release = pkg / "target/release"
            for file in ("Kamotsu.toml", "Kamotsu.lock"):
                require((pkg / file).read_bytes() == (archive / file).read_bytes(), "different " + file)
            for file in ("arith", "arith.ofuda"):
                require((release / file).read_bytes() == (archive / file).read_bytes(), "different " + file)
            def evidence(path):
                return {p.name: p.read_bytes() for p in (path / "arith.evidence").iterdir()}
            require(evidence(release) == evidence(archive), "different certificate payloads")
            if key in THEOREMS:
                rows = json.loads((release / "arith.ofuda").read_bytes())["obligations"]
                for i, (goal, row) in enumerate(zip(info["goals"], rows, strict=True)):
                    payload = release / "arith.evidence" / base.identity.file_key(row["evidence"])
                    file = f"trace{i}.json"
                    cfg = dict(env, MAKOTO_AUDIT_PACKAGE=str(pkg), MAKOTO_AUDIT_GOAL=goal["id"],
                               MAKOTO_AUDIT_EVIDENCE=str(payload), MAKOTO_AUDIT_TRACE=str(work / file))
                    subprocess.run([temp / "harness", "--ignored", "--exact", base.mixed.dag.TEST],
                                   env=cfg, cwd=work, check=True, stdout=subprocess.DEVNULL)
                    require((work / file).read_bytes() == (archive / file).read_bytes(), "different " + file)
            print(key, "matched", count, "receipts", flush=True)


def audit(key):
    proof = [part + str(i) for i in range(SAMPLES[key])
             for part in ("NativeInputs", "NativeGoal", "StructuredStep")]
    modules = [*SHARED, *("CoreVC" + s for s in proof)]
    modules += ["CoreVCStructured" + s for s in ("Packet", "Tags", "Authenticated", "Reject", "Example")]
    names = [base.NS + ".Structured." + name for name in
             ("sound", "track", "history", "Verified.answered", "Replay.sound", "Replay.total")]
    names += [base.NS + ".FullTrace.whole"]
    names += [NS + "." + name for name in ("identities", "accepted", "entire", "measured", "concrete", "whole")]
    bad = dict(zip(THEOREMS, BAD, strict=True))[key]
    names.append(base.NS + ".Structured." + bad + ".rejected")
    return verified.theorem_audit(modules, names, ("CoreVCStructuredReject", "CoreVCStructuredExample"))


def exercise(root, bundle, key):
    folder = bundle / key
    names = sorted(p.name for p in (folder / "arith.evidence").iterdir())
    return verified.local(root, key if key in THEOREMS else "Branch", [
        "--run", str(HERE / CONTROL), key, str(folder), *names])


def sources(files):
    return {**mixed.source_hashes(files), CONTROL: sha256((HERE / CONTROL).read_bytes()).hexdigest()}


def summary(inputs, copies, counts, reports, audits, controls):
    checked = {name for name in copies if name.startswith(("Branch/", "Loop/"))}
    checked.update(mixed.COMMON + "/" + name for name in SHARED)
    require(checked == reports.keys(), "incomplete theorem ledger")
    for key in THEOREMS:
        require(audits[key].startswith("Audited ") and audits[key].endswith(" theorem declarations."),
                "incomplete theorem audit")
    for key in SAMPLES:
        n = 9 if key == "Loop" else 1
        noun = "call" if n == 1 else "calls"
        require(controls[key] == f"{key} accepted two orders and rejected nine changes. "
                f"Both interpreters matched {n} {noun}.", "incomplete VM exercise " + key)
    return dict(inputs=inputs, sources=copies, counts=counts, reports=reports, audits=audits, controls=controls)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--native-tools", type=Path, help="also repeat the production builds and controls")
    parser.add_argument("--jobs", type=int, default=2)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--report", type=Path)
    group.add_argument("--check-report", type=Path)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("expected a positive job count")
    bundle = args.bundle.resolve(strict=True)
    inputs = read_inputs(bundle)
    with tempfile.TemporaryDirectory(prefix="structured-vc-") as tmp:
        root = Path(tmp).resolve()
        graph, files, counts = compose(root, bundle)
        copies = sources(files)
        if args.check_report:
            raw = args.check_report.read_bytes()
            require(sha256(raw).hexdigest() == PIN, "different report")
            report = json.loads(raw)
            checked = summary(inputs, copies, counts, report["reports"], report["audits"], report["controls"])
            require(mixed.canonical(checked) == raw, "changed release, proof sources or evidence")
            print("Matched", len(copies) - 1, "proof sources and all archived releases without Lean.")
        if args.native_tools:
            rebuild(bundle, args.native_tools)
        if args.report:
            require(not args.report.exists(), "choose a new report path")
            require(subprocess.check_output(["lean", "--version"], text=True).startswith("Lean (version 4.30.0,"),
                    "requires Lean 4.30.0")
            all_logs = mixed.replay(root, graph, args.jobs)
            logs = {name: log for name, log in all_logs.items()
                    if name.startswith(("Branch/", "Loop/")) or name.split("/")[-1] in SHARED}
            audits = {key: verified.local(root, key, ["--stdin"], audit(key)) for key in THEOREMS}
            controls = {key: exercise(root, bundle, key) for key in SAMPLES}
            result = mixed.canonical(summary(inputs, copies, counts, logs, audits, controls))
            require(sha256(result).hexdigest() == PIN, "unexpected proof report")
            with args.report.open("xb") as output:
                output.write(result)
            print("Replayed", len(all_logs), "modules.", sha256(result).hexdigest())


if __name__ == "__main__":
    main()
