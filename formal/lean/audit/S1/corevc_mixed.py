"""Recreate mixed control-flow receipts from separately pinned native releases."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import json
import os
from hashlib import sha256
from pathlib import Path
import shutil
import subprocess
import tempfile

import core_vc
import corevc_automatic as auto
import corevc_identity as identity
import corevc_native as base
import corevc_native_short as short
import corevc_verified as verified

HERE = Path(__file__).resolve().parent
POSITIVE = ("Count","Guarded","Nested")
NEGATIVE = ("Strict","GuardedStrict","NestedStall")
MODULES = tuple("CoreVCMixed"+s for s in ("","Stable","Cut","Cycle","Block","Table","Receipt"))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def goals(folder, dest):
    """Read each observer trace as a hint. Regenerate syntax, branch
    matrices and evidence in Lean before using its acceptance theorem."""
    info = json.loads((folder/"inventory.json").read_bytes())
    ofuda = json.loads((folder/"arith.ofuda").read_bytes())
    proofs = folder/"arith.evidence"
    inv = dict(definitions=base.production.DEFINITIONS,
               statements=[(g["id"],g["statement"]) for g in info["goals"]])
    n = base.identity.check(ofuda,inv,lambda k:(proofs/k).read_bytes())
    require(n == (12 if folder.name == "Nested" else 8) and len(list(proofs.iterdir())) == n, "wrong receipt count")
    cells = []
    common = None
    for i,(g,row) in enumerate(zip(info["goals"],ofuda["obligations"],strict=True)):
        witness = (proofs/base.identity.file_key(row["evidence"])).read_bytes()
        filename = f"trace{i}.json"
        raw = (folder/filename).read_bytes()
        t = json.loads(raw)
        (dest/filename).write_bytes(raw)
        parsed, matrices = base.observed(t,g,ofuda,row,witness)
        cells.append((len(witness),len(matrices),sum(map(len,matrices))))
        kernel = base.kernel_module(t["kernel"],ofuda["base"])
        if common is None:
            (dest/"CoreVCNativeKernel.lean").write_text(kernel)
            common = kernel
        require(common == kernel, "different arithmetic kernel")
        source = base.unit(i,t,g,witness,parsed,matrices,stop_first=False,joins=True)
        (dest/f"CoreVCNativeGoal{i}.lean").write_text(source)
        short.split(dest,i)
        (dest/f"CoreVCMixedStep{i}.lean").write_text(f"""import CoreVCNativeGoal{i}
import CoreVCMixedReceipt
namespace {base.NS}.Example.Verified
open Bridge Verify NativeProof EvidenceReplay Windows
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000
{auto.candidate(i,g,t,joins=True)}
#print axioms Automatic{i}.selected
#print axioms Automatic{i}.accepted
end {base.NS}.Example.Verified
""")
    return [sum(values) for values in zip(*cells)]

# Hints for reductions. Each entire block prefix is rechecked in the kernel.
MID = {
    "Count": [3109546456, 2628700325, 4258177039, 3757713791, 1002649890, 955642127, 2207213152, 952971501],
    "Guarded": [4182563619, 4161831010, 1307923208, 2987808847, 822120717, 855362206, 2491361382, 2405355531],
    "Nested": [2069278701, 1591221580, 760068038, 3648584138, 3880116524, 467885634, 3985027658, 1040749569],
}


def program(folder):
    raw = (folder/"core.json").read_bytes()
    info = json.loads((folder/"inventory.json").read_bytes())
    return f"""import CoreVCMixedEntryReceipt
import CoreVCNativeKernel

namespace {base.NS}.Example.CheckedMixed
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
def entry := (prog.fns[7]?).get (by core_refl)
def commands := (Entry.program entry).get (by core_refl)
theorem start : prog.entry = some 7 := by core_refl
theorem at_entry : prog.fns[7]? = some entry := by core_refl
theorem read_entry : Entry.program entry = some commands := by core_refl
theorem scan : Entry.scan prog entry commands [] = some () := by core_refl
theorem shape : Entry.shape prog 7 entry = true := by core_refl
theorem generated : MixedEntry.goals prog 7 entry = some observed.goals := by core_refl
theorem formatted_ok : formatted observed = true := by decide +kernel

#print axioms generated
#print axioms scan
end {base.NS}.Example.CheckedMixed
"""


def release(folder):
    info = json.loads((folder/"inventory.json").read_bytes())
    ledger = (folder/"arith.ofuda").read_bytes()
    doc = json.loads(ledger)
    quote, digest = verified.flow_terms.quote, base.mixed.digest
    keys, rows = {}, []
    source = [f"""import CoreVCMixedProgram

namespace {base.NS}.Example.CheckedMixed
open Bridge Verify NativeProof EvidenceReplay Windows SHA256
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000
"""]
    for i,(g,row) in enumerate(zip(info["goals"],doc["obligations"],strict=True)):
        key = base.identity.file_key(row["evidence"])
        evidence = (folder/"arith.evidence"/key).read_bytes()
        source.append(f"""
def Goal{i}.goal : Goal := {core_vc.goal(g)}
def proof{i} : Receipt := {verified.receipt(evidence,row["goal"])}
""")
        keys[key] = i
        rows.append(f'⟨{quote(row["id"])},{quote(row["class"])},proof{i}.digest,{quote(key)}⟩')
    files = base.ARR(f"({quote(key)},proof{keys[key]}.bytes)" for key in sorted(keys))
    receipts = base.ARR(f"proof{i}" for i in range(len(rows)))
    source.append(f"""
def manifest : List UInt8 := {verified.chunks(ledger)}
def doc : CoreJson.J := {base.production.tree(doc)}
def header : Published.Index := ⟨{digest(doc["core"])},base,{base.ARR(rows)}⟩
def files : Published.Files := {files}
def receipts : List Receipt := {receipts}
def pkg : Published.Package := ⟨octets,manifest,files⟩

theorem manifest_read : Verify.parse 256 manifest = some doc := by core_refl
#print axioms manifest_read
end {base.NS}.Example.CheckedMixed
""")
    return "".join(source)


def manifest(folder):
    return f"""import CoreVCMixedRelease

namespace {base.NS}.Example.CheckedMixed
open Bridge Verify NativeProof EvidenceReplay Windows SHA256
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

theorem manifest_encoded : CoreBytes.encode 256 doc = some (packBytes manifest) := by decide +kernel
theorem named : MixedEntry.mainOnly doc = true := by core_refl
theorem header_read : Published.decode doc = some header := by core_refl
theorem assigned : Published.attach files header.rows = some receipts := by core_refl
theorem exact_names : Published.Aligned files header.rows observed.goals := by decide +kernel
theorem projected : CoreBytes.Projected (packBytes octets) Schema.decode prog :=
  ⟨256,json,by rw [packed,encoded],decoded⟩

#print axioms projected
#print axioms assigned
#print axioms exact_names
#print axioms manifest_encoded
end {base.NS}.Example.CheckedMixed
"""


def tag_parts(folder):
    proofs = identity.binding_proofs((folder/"arith.ofuda").read_bytes(),
        json.loads((folder/"inventory.json").read_bytes()),(folder/"Prelude.lean").read_bytes(),
        MID[folder.name],"formatted_ok")
    # Keep the two reductions in separate Lean processes. The release
    # facts remain imported theorems, checked in the same dependency DAG.
    split = proofs.index("theorem front :")
    return proofs[:split],proofs[split:]


def hashes(folder):
    return f"""import CoreVCMixedManifest

namespace {base.NS}.Example.CheckedMixed
open Bridge Verify NativeProof EvidenceReplay Windows SHA256
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

{tag_parts(folder)[0]}
#print axioms original_text
#print axioms base_hash
#print axioms all_goals
end {base.NS}.Example.CheckedMixed
"""


def tags(folder):
    return f"""import CoreVCMixedHashes

namespace {base.NS}.Example.CheckedMixed
open Bridge Verify NativeProof EvidenceReplay Windows SHA256
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

{tag_parts(folder)[1]}
theorem identities : Identity.Bound preludeBytes pkg refs header observed.goals :=
  ⟨core_hash,definitions_hash,prelude_hash,all_goals,base_hash,all_files⟩

#print axioms core_hash
#print axioms identities
end {base.NS}.Example.CheckedMixed
"""


COMMON = verified.archive.COMMON
EXTENSION = ("CoreVCMixedEntry", "CoreVCMixedEntryReceipt", "CoreVCMixedTrace",
             "CoreVCMixedCoverage", "CoreVCStructuredEntry", "CoreVCStructuredTrace",
             "CoreVCStructuredCalls", "CoreVCStructuredReceipt", "CoreVCMixedStructuredTrace",
             "CoreVCMixedMachine")


def imports(text):
    return [name for line in text.splitlines() if line.startswith("import ")
            for name in line.split()[1:] if name.split(".")[0] not in ("Init","Std","Lean")]


def dependencies(root, names):
    common = root/COMMON
    common.mkdir(parents=True,exist_ok=True)
    graph = TopologicalSorter()
    files = {}
    for name, rel in base.modules(common,names):
        key = (COMMON,name)
        files[key] = common/rel
        graph.add(key,*[(COMMON,k) for k in imports(files[key].read_text())])
    return graph,files


def replay(root, graph, jobs):
    graph.prepare()
    reports, running = {}, {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            for key in graph.get_ready():
                running[pool.submit(verified.archive.replay,root,key)] = key
            completed,_ = wait(running, return_when=FIRST_COMPLETED)
            for future in completed:
                key = running.pop(future)
                reports["/".join(key)] = future.result()
                graph.done(key)
    return reports


def combined(folder):
    n = len(json.loads((folder/"inventory.json").read_bytes())["goals"])
    imports_ = "\n".join(f"import CoreVCMixedStep{i}" for i in range(n))
    rendered = base.ARR(f"Example.Goal{i}.goal" for i in range(n))
    payloads = base.ARR(f"Example.Goal{i}.receipt" for i in range(n))
    opts = base.ARR(f"Automatic{i}.suggestion" for i in range(n))
    choices = ",".join(f"Mixed.plans,Automatic{i}.selected" for i in range(n))
    series = "rfl"
    for i in reversed(range(n)):
        series = f"(Bool.and_eq_true _ _ |>.mpr ⟨Automatic{i}.accepted,{series}⟩)"
    return f"""import CoreVCMixedTags
{imports_}

namespace {base.NS}.Example.CheckedMixed
open Bridge Verify NativeProof Windows Verified
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

def plans : List Plan := {opts}
theorem inferred : Mixed.plans observed.goals receipts = some plans := by
  change Mixed.plans {rendered} {payloads} = some plans
  rw [{choices},Mixed.plans]
  rfl

theorem replayed : Verify.series kernel base observed.goals receipts plans = true :=
  {series}

theorem accepted : MixedEntry.check kernel preludeBytes pkg = true := by
  have fmt : formatted (Mixed.inventory observed.goals) = true := by
    have eq : Mixed.inventory observed.goals = observed := by
      unfold Mixed.inventory
      rw [lines_aligned]
      rfl
    rw [eq]
    exact formatted_ok
  have pass : MixedEntry.inspect kernel preludeBytes pkg = some true := by
    simp only [MixedEntry.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq]
    have bytes : CoreBytes.encode 256 json = some (packBytes octets) := by rw [packed,encoded]
    exact ⟨doc,manifest_read,header,header_read,refs,labels_read,json,parsed,prog,decoded,
      7,start,entry,at_entry,commands,read_entry,(),scan,observed.goals,generated,
      receipts,assigned,plans,inferred,
      ⟨⟨⟨⟨manifest_encoded,bytes,exact_names,identities⟩,named⟩,shape⟩,fmt⟩,replayed⟩
  rw [MixedEntry.check,pass]
  rfl

theorem entire : MixedEntry.Correct prog := (MixedEntry.total accepted).2 prog projected

def count := (prog.fns[5]?).get (by core_refl)
def decl := (body count).get (by core_refl)

theorem admitted (x : Int) (h : 0 ≤ x ∧ x ≤ 255) : Admitted count decl [x] := by
  have arity : count.params.length = 1 := by core_refl
  have ty : slot count 0 = some (.num .U8) := by core_refl
  have pre : decl.pre = [] := by core_refl
  refine ⟨arity.symm,?_,by simp [TrueAt,pre]⟩
  intro i v seen
  cases i with
  | zero => cases seen; exact ⟨_,ty,h⟩
  | succ => simp [initial] at seen

theorem all_inputs (x : Int) (h : 0 ≤ x ∧ x ≤ 255) :
    ∃ t, Calls.Answer count decl [x] t x ∧
      ∀ out, Calls.Mixed.Runs prog 5 [x] out ↔ out = (t,x) := by
  have main : prog.entry ≠ some 5 := by decide +kernel
  have fn : prog.fns[5]? = some count := by core_refl
  have read : body count = some decl := by core_refl
  obtain ⟨b,seen,total⟩ := entire.1 5 count (by decide) main fn
  cases Option.some.inj (read.symm.trans seen)
  obtain ⟨t,v,_,answer,_,unique⟩ := total [x] (admitted x h)
  have post := answer.2.2.1
  have same := answer.2.2.2.2 0 (by rw [show count.params.length = 1 by core_refl]; decide)
  rw [show decl.post = [.bin .eq .result (.localVar 0)] by core_refl] at post
  simp [TrueAt,eval,compute,same,initial] at post
  subst v
  exact ⟨t,answer,unique⟩

#print axioms inferred
#print axioms replayed
#print axioms accepted
#print axioms entire
#print axioms all_inputs
end {base.NS}.Example.CheckedMixed
"""


BAD = {
    "Strict": ("main::count#s4.precondition.1",3,[1,1,0,1,0,1]),
    "GuardedStrict": ("main::count#s6.precondition.1",3,[1,1,0,1,1,0,1]),
    "NestedStall": ("main::count#s5.termination.1",5,[1,1,0,1,0,1,1,1,1,1]),
}


def negative(folder):
    """Supply a falsifying valuation, never a hand-made verifier verdict."""
    name = folder.name
    bad,idx,values = BAD[name]
    data = json.loads((folder/"inventory.json").read_bytes())
    row = data["goals"][idx]
    require(row["id"] == bad and len(values) == len(row["binders"]),"unexpected counterexample")
    raw = (folder/"core.json").read_bytes()
    return f"""import CoreVCMixedReceipt
namespace {base.NS}.Mixed.{name}
open Bridge Windows NativeProof.CoreJson
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

private def witness : J := {base.production.tree(json.loads(raw))}
def raw : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def prog : Schema.Program := (Schema.decode witness).getD ⟨"",[],[],[],[],[],[],[],none⟩
def observed : Inventory := {core_vc.inventory(data)}
private def bad : Goal := {core_vc.goal(row)}

theorem projected : CoreBytes.Projected raw Schema.decode prog :=
  ⟨64,witness,by decide +kernel,by core_refl⟩
theorem matched : Calls.Mixed.accepts prog (Mixed.ranks prog) 32 observed = true :=
  Calls.Mixed.accepted_iff.mpr ⟨by core_refl,by decide +kernel⟩
theorem negative : observed.goals[{idx}]? = some bad ∧
    bad.id = {verified.flow_terms.quote(bad)} ∧ ¬ bad.valid := by
  refine ⟨rfl,rfl,?_⟩
  intro ok
  have witness := ok (fun i => ({values} : List Int)[i]?.getD 0)
  simp [bad,Fits,FitsAt,Holds,Term.holds,Term.val] at witness

theorem rejected : ¬ Valid observed.goals := fun valid =>
  negative.2.2 (valid _ (List.mem_of_getElem? negative.1))

#print axioms projected
#print axioms matched
#print axioms negative
#print axioms rejected
end {base.NS}.Mixed.{name}
"""


def create(root, bundle):
    graph,files = dependencies(root,["CoreVCMixedMachine","CoreVCNativeShortWire","audit.NativeProof.RuntimeTrace"])
    schedule = {}
    for key,negative_key in zip(POSITIVE,NEGATIVE,strict=True):
        folder, dest = bundle/key, root/key
        dest.mkdir()
        schedule[key] = goals(folder,dest)
        for suffix,fn in (("Program",program),("Release",release),("Manifest",manifest),
                          ("Hashes",hashes),
                          ("Tags",tags),("Authenticated",combined)):
            (dest/("CoreVCMixed"+suffix+".lean")).write_text(fn(folder))
        shutil.copyfile(HERE/"CoreVCMixedCaller.lean",dest/"CoreVCMixedCaller.lean")
        (dest/"CoreVCMixedReject.lean").write_text(negative(bundle/"fixtures"/negative_key))
        for path in sorted(dest.glob("*.lean")):
            files[key,path.stem] = path
        for path in sorted(dest.glob("*.lean")):
            needed = [(key,name) if (key,name) in files else (COMMON,name)
                      for name in imports(path.read_text())]
            require(all(k in files for k in needed),"missing Lean input "+path.stem)
            graph.add((key,path.stem),*needed)
    return graph,files,schedule


def source_hashes(files):
    return {"/".join(key):sha256(path.read_bytes()).hexdigest() for key,path in files.items()}


# The executable exercise is run by the VM outside the theorem graph.
# Bind both the saved and live controls to the same source bytes.
EXERCISE = "b88125c6a66ca297904772eef1aa9b87dd005c02b66290a20486b16d25943631"


def exercise_source():
    raw = (HERE/"CoreVCMixedExercise.lean").read_bytes()
    require(sha256(raw).hexdigest() == EXERCISE, "changed mixed machine exercise")
    return raw


def exercise(root, key, bundle):
    src = root/key/"CoreVCMixedExercise.lean"
    src.write_bytes(exercise_source())
    folder = bundle/key
    names = sorted(p.name for p in (folder/"arith.evidence").iterdir())
    env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[root/key,root/COMMON])),LEAN_NUM_THREADS="1")
    result = subprocess.run(["lean","-j1","-s131072","-M6500","-DwarningAsError=true","--run",
                             src,folder,*names],env=env,cwd=root/key,check=True,
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    return result.stdout.splitlines()


# These scripts run on standard input, so the Lean module list does
# not include them. Recreate and authenticate them in both modes.
AUDIT = {
    "Count": "686d3b8f5ec2978b0481b483905ad492fe5e796c3f635aa796286cde784c72e4",
    "Guarded": "42d81a840441fdb308d154a5295fb77b83ffe02b7b459de9630bf45fae287330",
    "Nested": "3faed79aa0736cda4bbc32714b375449f8dfd843000af832febacd2e4364a743",
}


# Check every declaration in the new theorem modules, including helper lemmas.
def audit(key, count):
    ns = "Makoto.S1.CoreVC."
    proof = base.NS+".Example.CheckedMixed."
    modules = [*MODULES,*EXTENSION]
    modules += [f"CoreVC{part}{i}" for i in range(count)
                for part in ("NativeInputs","NativeGoal","MixedStep")]
    modules.extend(("CoreVCMixedReject","CoreVCMixedProgram","CoreVCMixedRelease","CoreVCMixedManifest",
                    "CoreVCMixedHashes","CoreVCMixedTags","CoreVCMixedAuthenticated","CoreVCMixedCaller"))
    names = [ns+"Calls.Mixed."+name for name in
             ("footprint","cycle_sound","block_sound","deterministic","semantic")]
    names += [base.NS+"."+name for name in ("Mixed.total","MixedEntry.total","FullTrace.whole",
                                             "FullTrace.procedure","FullTrace.release","FullTrace.unique",
                                             "Machine.release","Machine.procedure","Machine.terminal",
                                             "Machine.progress","Machine.bounded")]
    names += [proof+name for name in ("identities","accepted","entire","all_inputs","concrete","slots","all_calls","machine")]
    bad = dict(zip(POSITIVE,NEGATIVE))[key]
    names.append(base.NS+".Mixed."+bad+".rejected")
    code = verified.theorem_audit(modules,names,("CoreVCMixedReject","CoreVCMixedCaller","CoreVCMixedMachine"))
    require(sha256(code.encode()).hexdigest() == AUDIT[key], "different assumption audit for "+key)
    return code


def summary(sources, counts, inputs, reports, audits, controls):
    require(sources.keys() == reports.keys(),"incomplete proof ledger")
    expect = ["Two orders accepted and eight changed releases refused.",
              "Both entry interpreters returned [9, 9, 255, 255]. Both traces contain count(9) = 9 and count(255) = 255."]
    samples = {"Count": (4785,266), "Guarded": (4795,266), "Nested": (10593,530)}
    for key in POSITIVE:
        steps,calls = samples[key]
        machine = f"Machine ran {steps} steps with {calls} matching calls and peak depth 2."
        require(controls[key] == [*expect,machine],"changed exercise results")
        require(audits[key].startswith("Audited ") and audits[key].endswith(" theorem declarations."),
                "changed assumption report")
    return dict(sources=sources, reports=reports, schedule=counts, inputs=inputs,
                audits=audits, controls=controls)


def review(root, bundle, counts, sources, reports, inputs):
    audits,controls = {},{}
    for key in POSITIVE:
        audits[key] = verified.local(root,key,["--stdin"],audit(key,inputs[key]["count"]))
        print(key,audits[key],flush=True)
        controls[key] = exercise(root,key,bundle)
    return summary(sources,counts,inputs,reports,audits,controls)


def inputs(bundle):
    result = {}
    for key in POSITIVE:
        folder = bundle/key
        raw = (folder/"core.json").read_bytes()
        ofuda = (folder/"arith.ofuda").read_bytes()
        doc = json.loads(ofuda)
        original = bundle/"fixtures"/key
        prior = json.loads((original/"arith.ofuda").read_bytes())
        require(doc["core"] == base.identity.tagged("core",raw) and
                doc["base"] == prior["base"] and doc["obligations"] == prior["obligations"],
                "changed private goals")
        values = {}
        for row in doc["obligations"]:
            rel = Path("arith.evidence")/base.identity.file_key(row["evidence"])
            data = (folder/rel).read_bytes()
            require(data == (original/rel).read_bytes(),"changed private receipt")
            values[row["id"]] = sha256(data).hexdigest()
        result[key] = dict(core=doc["core"],ofuda=base.identity.tagged("ofuda",ofuda),
                           count=len(values),files=values)
    return result


def canonical(report):
    return (json.dumps(report,indent=2,sort_keys=True)+"\n").encode()


PIN = "ae2300fd357813b025af7c3f64995a92a80b65512c7ac863297b704a3bf43a86"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--jobs",type=int,default=3)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--report",type=Path)
    group.add_argument("--check-report",type=Path)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("expected a positive job count")
    bundle = args.bundle.resolve(strict=True)
    exercise_source()
    original = inputs(bundle)
    with tempfile.TemporaryDirectory(prefix="mixed-vc-") as tmp:
        root = Path(tmp).resolve()
        graph,files,counts = create(root,bundle)
        sources = source_hashes(files)
        if args.check_report:
            for key in POSITIVE:
                audit(key,original[key]["count"])
            raw = args.check_report.read_bytes()
            require(sha256(raw).hexdigest()==PIN,"different report")
            report = json.loads(raw)
            rebuilt = summary(sources,counts,original,report["reports"],report["audits"],report["controls"])
            require(canonical(rebuilt)==raw,"different release or sources")
            print("Checked saved mixed proof ledger for",len(sources),"modules and three releases.")
        else:
            require(not args.report.exists(),"choose a new output path")
            require(subprocess.check_output(["lean","--version"],text=True).startswith("Lean (version 4.30.0,"),
                    "requires Lean 4.30.0")
            logs = replay(root,graph,args.jobs)
            report = review(root,bundle,counts,sources,logs,original)
            with args.report.open("xb") as f:
                f.write(canonical(report))
            print("Replayed",len(sources),"modules.",sha256(canonical(report)).hexdigest())


if __name__ == "__main__":
    main()
