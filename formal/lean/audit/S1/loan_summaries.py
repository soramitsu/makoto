"""Prove relational call summaries over the checked length-selector packets."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

import loan_lengths as lengths

machine, check, obs = lengths.machine, lengths.check, lengths.obs
NS = "Makoto.S1.Loans.Nested.Borrow.Summary"
POSITIONS = [4,5,7,11,12,13,14]
CASES = range(6)


def instance(owner, k):
    """Read the archived octets, native selectors and ordered Ukehi clauses."""
    prefix = f"Index{k}"
    folder = owner/"certificate/observed"/prefix
    raw = owner/"s1/nested-indices"/prefix
    inventory = obs.read(raw.with_suffix(".inventory.json"))
    doc = obs.read(folder/"arith.ofuda")
    core = raw.with_suffix(".core.json").read_bytes()
    check(inventory["core"]==doc["core"]==obs.tagged("core",core),"index Core mismatch")
    parts = [f"""import LoanSummaryRelease

namespace {NS}.Source{k}
open NativeProof CoreJson EvidenceReplay Windows Sequence.Certificates Sequence.Demo
open Lengths Lengths.Merged
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def tree : J := {lengths.tree(json.loads(core))}
def program : Schema.Program := (Schema.decode tree).getD ⟨"",[],[],[],[],[],[],[],none⟩
theorem encoded : CoreBytes.encode 64 tree = some {prefix}.raw := by decide +kernel
theorem received : CoreBytes.Projected {prefix}.raw Schema.decode program :=
  ⟨64,tree,encoded,by core_refl⟩
theorem parsed : Sequence.graph program = some (series {k}) := by core_refl
theorem shape : Check.Shape program {k} := by constructor <;> core_refl
"""]
    for i in POSITIONS:
        g = inventory["goals"][i-1]
        record = doc["obligations"][i-1]
        file = folder/"arith.evidence"/obs.identity.file_key(record["evidence"])
        data = file.read_bytes()
        check(obs.tagged("evidence",data)==record["evidence"] and
              (g["id"],g["digest"])==(record["id"],record["goal"]), "changed receipt")
        generated = lengths.evidence(i,(g,json.loads(data),data),linked=True)
        old = "Sequence.Certificates.Link.Combined"
        check(generated.count(old)==3, "unexpected issuer references")
        parts.append(generated.replace(old,"Sequence.Certificates."+prefix))
    parts.append(f"""
def tickets : Batch := ⟨{','.join(f'ticket{i}' for i in POSITIONS)}⟩

theorem passed : Check.Valid {k} tickets :=
  ⟨{','.join(f'grant{i}' for i in POSITIONS)}⟩

theorem verified : Summary.Release .single {k} {prefix}.raw program
    {prefix}.identities {prefix}.files tickets := by
  refine derive (kind := .single) (k := {k}) received parsed {prefix}.issued ?_
    (Check.certified shape passed)
  constructor <;> exact ⟨rfl,rfl⟩

end {NS}.Source{k}
""")
    return "".join(parts)


HAND = "Rules Sound Values Put Relay Check Release Family Controls Interface".split()
ROOT = "LoanSummaryInterface"
PRINCIPAL = """respects accurate deterministic blockWP goals sound refuse sameRestore installed
single leaf putReturn fan relay dispatch closed precise Check.certified derive combined
Release.projected Release.output combinedOutput recorded necessary family output
Controls.falseOutput Controls.noReply Controls.weakChild Controls.noDescent Controls.stalePosition""".split()
COMPATIBLE = ["entire","received","combinedEntire","linked"]
BASE = NS.rsplit(".",1)[0]
BLOCKED = [BASE+".Sequence."+name for name in (
    "simulate","walk","forecast","predicted","conditions","Covers","Entire","entire","conclude")]
BLOCKED.extend(BASE+".Lengths.Calls."+name for name in ("residual","Remaining","entire"))
PIN = "c07ea49f72f5a5bd859ceb832772c20430eae040b87067f5b9bfb680b65ded1f"


def assertions():
    topics = [*PRINCIPAL]
    for k in CASES:
        topics.extend(f"Source{k}.{key}" for key in
                      ["shape","passed","verified",*(f"original{i}" for i in POSITIONS)])
    return [NS+"."+part for part in topics]


def names(xs):
    return ",\n      ".join(chr(96)+x for x in xs)


def dependency_audit(modules):
    """Walk terms and type dependencies, including theorem bodies."""
    return """import Lean
import LoanSummaryControls
import LoanSummaryFamily
open Lean

private def inspectGraph (env : Environment) (blocked : Array Name) (seeds : List Name) :
    Elab.Command.CommandElabM (Nat × Option Name) := do
  let mut queue := seeds
  let mut visited : NameSet := {}
  let mut count := 0
  for _ in [:1000000] do
    let head :: tail := queue | return (count,none)
    queue := tail
    if visited.contains head then continue
    if blocked.contains head then return (count,some head)
    visited := visited.insert head
    count := count + 1
    let some info := env.find? head | throwError "absent dependency {head}"
    for dep in info.getUsedConstantsAsSet do
      unless visited.contains dep do queue := dep :: queue
  throwError "dependency budget exhausted"

set_option maxHeartbeats 120000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let blocked := #[BLOCKED]
  for b in blocked do
    unless env.contains b do throwError "unresolved exclusion {b}"
  let mut roots := [ROOTS]
  for mod in #[MODULES] do
    let some i := env.getModuleIdx? mod | throwError "missing {mod}"
    let some data := env.header.moduleData[i]? | throwError "absent {mod}"
    for decl in data.constants do roots := decl.name :: roots
  let (n,hit) ← inspectGraph env blocked roots
  if let some bad := hit then throwError "unexpected semantic dependency {bad}"
  let (_,control) ← inspectGraph env #[DELIBERATE] [CONTROL]
  unless control == some DELIBERATE do throwError "missed the old prediction dependency"
  logInfo m!"Visited {n} declarations. Excluded {blocked.size} dependencies. Control detected."
""".replace("BLOCKED",names(BLOCKED)).replace("ROOTS",names(assertions())).replace(
        "MODULES",names(sorted(set(modules)-{ROOT}))).replace(
        "DELIBERATE",names([BASE+".Sequence.forecast"])).replace(
        "CONTROL",names([BASE+".Lengths.Merged.total"]))


def projection(owner,artifacts):
    packet = artifacts/"lengths"
    parent,extra,_,observed = lengths.projection(owner,artifacts,packet)
    raw = (packet/"report.json").read_bytes()
    check(sha256(raw).hexdigest()==lengths.PIN,"wrong parent report")
    prior = json.loads(raw)
    check(lengths.rebase.summary(observed,prior["replay"],prior["assumptions"])==raw,
          "parent assumptions, inputs or sources changed")
    parent.update(extra)
    new = {"LoanSummary"+x:(machine.HERE/f"LoanSummary{x}.lean").read_text() for x in HAND}
    for k in CASES:
        new[f"LoanSummaryIndex{k}"] = instance(owner,k)
    check(not parent.keys() & new.keys(),"proof shadowing")
    needed = machine.closure({**parent,**new},[ROOT])
    check(new.keys()<=needed.keys(),"missing module")
    dependencies = {name:source for name,source in parent.items() if name in needed}
    targets = [*assertions(),*(NS+"."+name for name in COMPATIBLE)]
    audit = lengths.rebase.scalar.verified.theorem_audit(sorted(new),targets,[ROOT])
    sweep = dependency_audit(new.keys())
    inputs = dict(parent=lengths.PIN,prior=machine.digests(dependencies),extension=machine.digests(new),
                  audit=sha256(audit.encode()).hexdigest(),sweep=sha256(sweep.encode()).hexdigest(),
                  controls=[n for n in PRINCIPAL if n.startswith("Controls.")],
                  exclusions=BLOCKED,archives=list(CASES),positions=POSITIONS)
    return dependencies,new,audit,sweep,inputs


def summary(inputs,replay,assumptions,dependencies):
    prior = lengths.rebase.summary(inputs,replay,assumptions)
    check(len(dependencies)==1 and dependencies[0].startswith("Visited ") and
          dependencies[0].endswith(f" declarations. Excluded {len(BLOCKED)} dependencies. Control detected."),
          "changed semantic audit")
    return lengths.rebase.scalar.canonical(dict(**json.loads(prior),dependencies=dependencies))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bundle",required=True,type=Path,help="ownership packet or enclosing bundle")
    parser.add_argument("--artifacts",required=True,type=Path,help="combined, rebase and lengths parent inputs")
    parser.add_argument("--checked-dependencies",action="append",type=Path)
    parser.add_argument("--emit",type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--report",type=Path)
    mode.add_argument("--check-report",type=Path)
    args = parser.parse_args()
    owner = args.bundle.resolve()
    if (owner/"ownership").is_dir():
        owner /= "ownership"
    check(not (args.check_report and args.checked_dependencies),"no offline object reuse")
    check(not args.report or not args.report.exists(),"choose a new report")
    prior,new,audit,sweep,inputs = projection(owner,args.artifacts.resolve())
    print(f"Matched {len(prior)} parent sources, {len(new)} summary modules, six index releases "
          "and the combined release.",flush=True)
    if args.emit:
        args.emit.mkdir()
        for name,code in {**prior,**new}.items():
            dest = args.emit/lengths.rebase.loans.proof.file(name)
            dest.parent.mkdir(exist_ok=True,parents=True)
            dest.write_text(code)
        (args.emit/"LoanSummaryAudit.lean").write_text(audit)
        (args.emit/"LoanSummaryDependencies.lean").write_text(sweep)
    if args.check_report:
        raw = args.check_report.read_bytes()
        check(sha256(raw).hexdigest()==PIN,"changed summary report")
        report = json.loads(raw)
        check(summary(inputs,report["replay"],report["assumptions"],report["dependencies"])==raw,
              "source, dependency, proof or observation changed")
        print("Reconstructed the sealed summary report without Lean or native tools.")
        return
    version = subprocess.check_output(["lean","--version"],text=True).strip()
    check(version.startswith("Lean (version 4.30.0,"),"requires Lean 4.30.0")
    with tempfile.TemporaryDirectory(prefix="summary-kernel-") as tmp:
        folder = Path(tmp).resolve()
        if args.checked_dependencies:
            machine.load_dependencies(folder,args.checked_dependencies,prior)
            print("Reusing previously checked dependencies.",flush=True)
        else:
            machine.replay(folder,prior,1)
        replay = machine.replay(folder,new,1)
        assumptions = machine.execute(folder,["--stdin"],audit)
        dependencies = machine.execute(folder,["--stdin"],sweep)
    raw = summary(inputs,replay,assumptions,dependencies)
    with args.report.open("xb") as f:
        f.write(raw)
    print(assumptions[0],dependencies[0],"Report",sha256(raw).hexdigest())


if __name__=="__main__":
    main()
