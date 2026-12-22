"""Propose concrete reductions for the early-return transfer example."""
import json

import corevc_mixed as mixed

NS = mixed.base.NS + ".OpenBoxes.Sample"
HEADER = f"""
namespace {NS}
open Bridge Verify NativeProof EvidenceReplay Windows SHA256
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000
"""
END = "end " + NS + "\n"
BOUNDARY = [4140433594, 3933023890, 956998909, 1716837787,
            3288624652, 371807747, 666769955, 594425137]


def modules(folder, prelude):
    raw = (folder / "arith.ofuda").read_bytes()
    doc = json.loads(raw)
    inventory = json.loads((folder / "inventory.json").read_bytes())
    program = mixed.program(folder).split("def entry :=", 1)[0].split("def octets :", 1)[1]
    data = {"Program": "import OpenBoxesLedger\n" + HEADER + "def octets :" + program + """
def table : Linear.Table := (Linear.interpret prog).getD []
theorem interpreted : Linear.interpret prog = some table := by core_refl
theorem eligible : table.all Linear.OpenBoxes.eligible = true := by core_refl
theorem generated : Mutable.generate (table.map Linear.erase) = some observed.goals := by core_refl
theorem formatted_ok : formatted observed = true := by decide +kernel
theorem wellFormed : observed.wellFormed = true := by decide +kernel

#print axioms interpreted
#print axioms generated
#print axioms formatted_ok
#print axioms wellFormed
""" + END}
    source = mixed.release(folder).split("def Goal0.goal :", 1)[1].split("end " + mixed.base.NS, 1)[0]
    data["Package"] = ("import OpenBoxesProgram\n" + HEADER +
                       "def base : EvidenceReplay.Bytes := " + mixed.base.mixed.digest(doc["base"]) +
                       "\n\ndef Goal0.goal :" + source + END)
    source = mixed.manifest(folder).split("theorem manifest_encoded :", 1)[1].split("end " + mixed.base.NS, 1)[0]
    data["Manifest"] = "import OpenBoxesPackage\n" + HEADER + "theorem manifest_encoded :" + source + END
    binding = mixed.identity.binding_proofs(raw, inventory, prelude, BOUNDARY, "formatted_ok")
    head, tail = binding.split("theorem front :", 1)
    data["Hashes"] = ("import OpenBoxesManifest\n" + HEADER + head +
                      "#print axioms all_files\n#print axioms all_goals\n#print axioms base_hash\n" + END)
    tail = tail.replace("(64*64)", "(48*64)").replace("(n := 64)", "(n := 48)")
    data["Tags"] = "import OpenBoxesHashes\n" + HEADER + "theorem front :" + tail + """
theorem identities : Identity.Bound preludeBytes pkg refs header observed.goals :=
  ⟨core_hash,definitions_hash,prelude_hash,all_goals,base_hash,all_files⟩

#print axioms identities
""" + END
    for i in range(2):
        data[f"Case{i}"] = receipt(folder, i)
    return {"OpenBoxes" + key: source for key, source in data.items()}


def receipt(folder, i):
    doc = json.loads((folder / "arith.ofuda").read_bytes())
    name = mixed.base.identity.file_key(doc["obligations"][i]["evidence"])
    ws = json.loads((folder / "arith.evidence" / name).read_bytes())["weights"]
    return "import OpenBoxesPackage\nimport OpenLoansDirect\n" + HEADER + f"""
namespace Case{i}
def weights : List Weights := {ws}
def plan := Mixed.estimate Goal{i}.goal weights
def input := (Verify.compile plan Goal{i}.goal).get (by core_refl)
theorem compiled : Verify.compile plan Goal{i}.goal = some input := by core_refl
theorem wire : EvidenceWire.canonical (direct (proof{i}.expected base Goal{i}.goal) weights) =
    some proof{i}.bytes :=
  ShortWire.canonical (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem visits : MixedVisitLimits.eligible input.claim input.ps = true := by decide +kernel
theorem accepted : OpenLoans.one Example.kernel base Goal{i}.goal proof{i} plan = true ∧
    original proof{i}.bytes = some (direct (proof{i}.expected base Goal{i}.goal) weights) :=
  OpenLoans.direct_check ⟨rfl,rfl⟩ wire (by decide +kernel) compiled visits (by decide +kernel)
theorem inferred : Mixed.suggest Goal{i}.goal proof{i} = some plan := by
  rw [Mixed.suggest,accepted.2]
  rfl
#print axioms compiled
#print axioms wire
#print axioms visits
#print axioms accepted
#print axioms inferred
end Case{i}
""" + END
