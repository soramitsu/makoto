"""Check the nonempty scalar entry extension against an archived and a fresh release."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import corevc_identity as parent
from corevc_identity import checked, base
from corevc_verified import archive

HERE = Path(__file__).resolve().parent
INPUT = HERE / "entry_loop"
MODULES = ("CoreVCEntry", "CoreVCEntryTable", "CoreVCEntryRelease",
           "CoreVCEntryObserved", "CoreVCEntryExample")
EXERCISE = "CoreVCEntryExercise"
PINS = {
    "arith.ofuda": "14ee19ed1867099d5e2b96294eecbd0a376cffbadffad876e13d853cc2a61254",
    "core.json": "69b26eb374792dbd2e3a20c8bc21870d802de886d9dac216bb0fe4aeee16cd06",
    "main.mkt": "fb84d5b768b15d73fd8654b9ab5515b72842ce25fc39ab927570075735a93513",
}
COMPILER = "397fa13b7835d1847ee53d1553a181b15cdf76d772ef35d3f4295d0febeae3c3"
REPORT = "e9971ca0d56b90ecb128a4438772adfead099fa519279355bfc6031a03edeff4"
STEPS = (parent.automatic.AUTO, parent.published.PUBLISHED, parent.IDENTITY)
AUDIT = checked.audit(MODULES,
    ("Entry.arguments", "Entry.complete", "Entry.dispatch_eq", "Entry.direct_eq", "Entry.transfer",
     "Entry.main", "Entry.check_iff", "Entry.sound", "Entry.total", "Entry.Sample.core_identity",
     "Entry.Sample.authenticated", "Entry.Sample.verified", "Entry.Sample.count_result",
     "Entry.Sample.concrete", "Entry.Sample.locals"), imports=())


def digest(raw):
    return sha256(raw).hexdigest()


def release_bytes(bundle):
    """The two Ofudas share all fields except these three. Check the full
    resulting bytes against the separately observed entry release digest."""
    folder = bundle / "s1/loop/locked/target/release"
    old = json.loads((folder / "arith.ofuda").read_bytes())
    raw = (INPUT / "release-fields.json").read_bytes()
    changed = json.loads(raw)
    if (raw != base.identity.canonical(changed) or changed.keys() != {"codegen", "core", "sources"} or
            any(old.get(key) == value for key, value in changed.items())):
        raise ValueError("different changed release fields")
    new = old | changed
    ledger = base.identity.canonical(new)
    if (digest(ledger) != PINS["arith.ofuda"] or new["entry_points"] != ["main::main"] or
            len(new["obligations"]) != 6 or
            new["core"] != base.identity.tagged("core", (INPUT / "core.json").read_bytes())):
        raise ValueError("unmatched entry release")
    return ledger


def inputs(bundle):
    for key in ("core.json", "main.mkt"):
        if digest((INPUT / key).read_bytes()) != PINS[key]:
            raise ValueError("changed entry fixture " + key)
    data = bundle / "s1/loop/locked/target/release/arith.evidence"
    return release_bytes(bundle), {p.name: p.read_bytes() for p in data.iterdir()}


def verify_release(tool, ledger, evidence):
    with tempfile.TemporaryDirectory(prefix="entry-locked-") as tmp:
        root = Path(tmp).resolve()
        frozen = root / "kamotsu"
        shutil.copyfile(tool, frozen)
        frozen.chmod(0o500)
        if digest(frozen.read_bytes()) != COMPILER:
            raise ValueError("different native verifier")
        env = dict(os.environ, PATH=str(root / "empty"), ELAN_HOME=str(root / "absent"),
                   KAMOTSU_EVIDENCE_CACHE="off", KAMOTSU_JOBS="1")
        pkg = base.release(root, frozen, (INPUT / "main.mkt").read_bytes(), env)
        out = pkg / "target/release"
        if (digest(frozen.read_bytes()) != COMPILER or
                (out / "arith.ofuda").read_bytes() != ledger or
                {p.name: p.read_bytes() for p in (out / "arith.evidence").iterdir()} != evidence):
            raise ValueError("different native release bytes")
        print("Matched both generated releases and the six archived payloads.", flush=True)


def instance(ledger):
    raw = (INPUT / "core.json").read_bytes()
    doc = json.loads(ledger)
    series = "rfl"
    for i in reversed(range(6)):
        series = f"(Bool.and_eq_true _ _ |>.mpr ⟨Automatic{i}.accepted,{series}⟩)"
    return f"""import CoreVCEntryRelease
import CoreVCNativeIdentified

namespace Makoto.S1.CoreVC.Native.Entry.Sample
open Bridge Verify NativeProof EvidenceReplay Windows SHA256 Example Example.Verified
open Makoto.S1.CoreVC.Loop.Count
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

def octs : Octets := {checked.chunks(raw)}
def tree : CoreJson.J := {base.production.tree(json.loads(raw))}
def ledger : Octets := {checked.chunks(ledger)}
def decodedLedger : CoreJson.J := {base.production.tree(doc)}
def index : Published.Index := {{Example.Verified.header with core := {base.mixed.digest(doc['core'])}}}
def release : Published.Package := ⟨octs,ledger,files⟩
def actual : Schema.Program :=
  (Schema.decode tree).getD ⟨"",[],[],[],[],[],[],[],none⟩
def caller := (actual.fns[6]?).get (by core_refl)
def cmds := (program caller).get (by core_refl)
def count := (actual.fns[5]?).get (by core_refl)
def decl := (body count).get (by core_refl)
def payload := frame "core" octs

theorem core_read : Verify.parse 256 octs = some tree := by core_refl
theorem bytes : CoreBytes.encode 256 tree = some (packBytes octs) := by decide +kernel
theorem projected : CoreBytes.Projected (packBytes octs) Schema.decode actual :=
  ⟨256,tree,bytes,by core_refl⟩
theorem doc_read : Verify.parse 256 ledger = some decodedLedger := by core_refl
theorem canonical : CoreBytes.encode 256 decodedLedger = some (packBytes ledger) := by decide +kernel
theorem fields : Published.decode decodedLedger = some index := by core_refl
theorem genesis : Identity.labels decodedLedger = some refs := by core_refl
theorem first_half : chain SHA256.initial ((pad payload).take (64*64)) = boundary := by
  rw [show (pad payload).take (64*64) = (pad coreFrame).take (64*64) by decide +kernel]
  exact front
theorem second_half : SHA256.output (chain boundary ((pad payload).drop (64*64))) = index.core :=
  by decide +kernel
theorem core_identity : tagged "core" octs = some index.core :=
  SHA256.split (xs := payload) (n := 64) (by decide +kernel) (by decide +kernel) first_half second_half

theorem same_goals :
    (Auto.mode (table actual 6 caller)).goals (table actual 6 caller) 32 = some observed.goals :=
  by core_refl
theorem correct_inventory : Entry.inventory actual 6 caller observed.goals = true := by
  apply mode_iff.mpr
  refine ⟨same_goals,?_⟩
  decide +kernel
theorem valid_receipts : series kernel index.base observed.goals packet.receipts suggestions = true :=
  {series}
theorem authenticated : Entry.check kernel preludeBytes release = true := by
  refine Entry.check_iff.mpr ⟨decodedLedger,index,refs,tree,actual,6,caller,cmds,
    observed.goals,packet.receipts,suggestions,doc_read,fields,genesis,core_read,?_,?_,?_,?_,?_,
    same_goals,assigned,selected,canonical,bytes,exact_names,
    ⟨core_identity,definitions_hash,prelude_hash,all_goals,base_hash,all_files⟩,?_,?_,
    correct_inventory,valid_receipts⟩ <;> core_refl
theorem verified : Entry.Correct actual :=
  (Entry.total authenticated).2 actual projected

#print axioms core_identity
#print axioms same_goals
#print axioms authenticated
#print axioms verified
end Makoto.S1.CoreVC.Native.Entry.Sample
"""

def sources(ledger):
    return {name: (instance(ledger).encode() if name == "CoreVCEntryObserved" else
                   (HERE / (name + ".lean")).read_bytes()) for name in (*MODULES, EXERCISE)}


def imports(bundle):
    with tempfile.TemporaryDirectory(prefix="entry-imports-") as tmp:
        _, files = archive.plan(bundle, Path(tmp).resolve())
        result = {key: path.read_bytes() for key, path in files.items() if key[0] in ("loop", archive.COMMON)}
    for name in checked.VERIFIER:
        result[archive.COMMON, name] = (HERE / (name + ".lean")).read_bytes()
    result["loop", "CoreVCNativePacket"] = checked.instance(bundle, "loop").encode()
    for step in STEPS:
        for name in step.shared:
            result[archive.COMMON, name] = (HERE / (name + ".lean")).read_bytes()
        result["loop", step.proof] = step.generate(bundle, "loop").encode()
    if len(result) != 212:
        raise ValueError("different dependency count")
    return result


def trusted(root, bundle, objects, prior):
    parent.automatic.offline(bundle, prior, STEPS)
    for (group, name), source in imports(bundle).items():
        path = Path(group) / name.replace(".", "/")
        rel = path.with_suffix(".lean")
        if source != (objects / rel).read_bytes():
            raise ValueError("different trusted source " + name)
        (root / rel).parent.mkdir(parents=True, exist_ok=True)
        (root / rel).write_bytes(source)
        artifact = path.with_suffix(".olean")
        shutil.copyfile(objects / artifact, root / artifact)
    return json.loads(prior.read_bytes())


def replay(root, prior, ledger):
    if digest(parent.automatic.encode(prior)) != parent.PIN:
        raise ValueError("different parent audit")
    code = sources(ledger)
    logs = {}
    for name in MODULES:
        (root / "loop" / (name + ".lean")).write_bytes(code[name])
        logs[name] = archive.replay(root, ("loop", name))
    audit = checked.local(root, "loop", ["--stdin"], AUDIT)
    (root / "loop" / (EXERCISE + ".lean")).write_bytes(code[EXERCISE])
    controls = checked.local(root, "loop", ["--run", EXERCISE + ".lean"])
    print(audit, controls, flush=True)
    return dict(identity=prior, inputs=PINS, reports=logs, audit=audit, controls=controls,
                sources={k: digest(raw) for k, raw in code.items()})


def offline(bundle, report, ledger):
    raw = report.read_bytes()
    if digest(raw) != REPORT:
        raise ValueError("different entry report")
    info = json.loads(raw)
    with tempfile.TemporaryDirectory(prefix="entry-report-") as tmp:
        prior = Path(tmp) / "identity.json"
        prior.write_bytes(parent.automatic.encode(info["identity"]))
        parent.automatic.offline(bundle, prior, STEPS)
    if info["inputs"] != PINS or info["sources"] != {k: digest(raw) for k, raw in sources(ledger).items()}:
        raise ValueError("changed source or input")
    print("Matched entry fixture, all proof sources and the pinned parent audit without Lean.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bundle", type=Path, required=True)
    p.add_argument("--jobs", type=int, default=2, choices=(1, 2))
    p.add_argument("--kamotsu", type=Path, help="rebuild and independently verify with the pinned compiler")
    p.add_argument("--trusted-objects", type=Path)
    p.add_argument("--identity-report", type=Path)
    out = p.add_mutually_exclusive_group(required=True)
    out.add_argument("--report", type=Path)
    out.add_argument("--check-report", type=Path)
    a = p.parse_args()
    if bool(a.trusted_objects) != bool(a.identity_report) or (a.trusted_objects and a.check_report):
        p.error("supply both --trusted-objects and --identity-report, with --report only")
    bundle = a.bundle.resolve(strict=True)
    ledger, evidence = inputs(bundle)
    if a.kamotsu:
        verify_release(a.kamotsu, ledger, evidence)
    if a.check_report:
        return offline(bundle, a.check_report, ledger)
    if not subprocess.check_output(["lean", "--version"], text=True).startswith("Lean (version 4.30.0,"):
        raise SystemExit("expected Lean 4.30.0")
    with tempfile.TemporaryDirectory(prefix="entry-audit-") as tmp:
        root = Path(tmp).resolve()
        if a.trusted_objects:
            print("Trusting 212 source-matched objects from the prior replay.", flush=True)
            prior = trusted(root, bundle, a.trusted_objects.resolve(strict=True), a.identity_report)
        else:
            prior = checked.append(root, bundle, a.jobs, archive.check(root, bundle, a.jobs))
            for step in STEPS:
                prior = step.append(root, bundle, a.jobs, prior)
        report = replay(root, prior, ledger)
    with a.report.open("xb") as f:
        f.write(parent.automatic.encode(report))


if __name__ == "__main__":
    main()
