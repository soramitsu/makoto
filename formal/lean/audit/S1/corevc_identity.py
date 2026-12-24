"""Check tagged release identities and the underlying scalar proofs on four packages."""
import json

import corevc_published as published
from corevc_published import automatic, checked, base

SHARED = ("CoreVCNativeSHA", "CoreVCNativeIdentity", "CoreVCNativeIdentityControls")
PROOF = "CoreVCNativeIdentified"
EXERCISE = "CoreVCNativeIdentityExercise"
PIN = "4df81ad9095054b43207da454e35658f128d75787a028cd105018328f0addd8f"

# Candidate intermediate chaining values after 64 full blocks of
# domain-separated Core. Each is established by a kernel reduction.
MID = {
    "minimum": (1836293472, 4034419781, 2890054486, 3868497867, 2609302089, 4207977577, 3036250468, 3370667114),
    "distance": (2256289614, 2420321062, 346613594, 3504277367, 1058641962, 2925992661, 631265312, 3134546809),
    "loop": (128345050, 483045288, 3796156380, 2389959908, 1691178234, 2217510605, 4104217434, 2530479152),
    "rec": (2510888568, 2656081003, 3705839379, 723291376, 3394913229, 2933643893, 1832525919, 582703313),
}

AUDIT = checked.audit(
    (*automatic.SHARED, automatic.PROOF, *published.SHARED, published.PROOF, *SHARED, PROOF),
    ("Auto.total", "Published.sound", "Published.file_order", "Identity.sound", "Identity.evidence",
     "Identity.total", "Identity.goal_at", "Identity.wrong_core", "Identity.wrong_file",
     "Identity.wrong_prelude", "Example.Verified.original_text", "Example.Verified.ordered_base",
     "Example.Verified.authenticated", "Example.Verified.authenticated_correct"),
    imports=("CoreVCNativeIdentityControls",))


def instance(bundle, table):
    ns, _, _ = checked.MODES[table]
    folder = bundle / "s1" / table
    raw = (folder / "locked/target/release/arith.ofuda").read_bytes()
    inventory = json.loads((folder / "inventory.json").read_bytes())
    bindings = binding_proofs(raw, inventory, base.identity.PRELUDE.read_bytes(), MID[table],
                              "(mode_iff.mp (show chosen.accepts prog 32 observed = true from matched)).2")
    return f"""import CoreVCNativeIdentity
import CoreVCNativeRelease

namespace {base.NS}.Example.Verified
open Bridge Verify NativeProof EvidenceReplay Windows SHA256
open Makoto.S1.CoreVC.{ns}
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

{bindings}theorem authenticated : Identity.check kernel preludeBytes pkg = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨release_ok,?_⟩
  exact (Identity.exact_iff doc header json prog observed.goals manifest_read header_read parsed
    decoded generated).mpr ⟨refs,labels_read,core_hash,definitions_hash,prelude_hash,
      all_goals,base_hash,all_files⟩

theorem authenticated_correct : Auto.Correct prog :=
  (Identity.total authenticated).2 prog
    (show CoreBytes.Projected (packBytes octets) Schema.decode prog from
      ⟨256,json,by rw [packed,encoded],decoded⟩)

#print axioms original_text
#print axioms all_goals
#print axioms all_files
#print axioms prelude_hash
#print axioms definitions_hash
#print axioms base_hash
#print axioms core_hash
#print axioms authenticated
#print axioms authenticated_correct
end {base.NS}.Example.Verified
"""


def binding_proofs(raw, inventory, prelude, state, alignment):
    """Render shared tagged-hash goals given a proof of formatted statements."""
    manifest = json.loads(raw)
    rows = manifest["obligations"]
    count = len(rows)
    digest = base.mixed.digest
    quote = checked.flow_terms.quote
    mid = ",".join(map(str, state))
    d = manifest["toolchain"]
    original = base.ARR(f'({quote(g["id"])},{quote(g["statement"])})' for g in inventory["goals"])
    files = sorted((base.identity.file_key(r["evidence"]), i) for i, r in enumerate(rows))
    base_payload = base.identity.canonical({"definitions": manifest["definitions"],
                                            "goals": [[row["id"], row["goal"]] for row in rows],
                                            "kernel": d["build"], "prelude": d["prelude"], "support": []})
    parts = [f"""def refs : Identity.Labels := ⟨{digest(manifest["definitions"])},{digest(d["prelude"])},{digest(d["build"])}⟩
def originalStatements : List (String × String) := {original}
def preludeBytes : Octets := {checked.chunks(prelude)}
def ledgerId : Octets := {digest(base.identity.tagged("ofuda", raw))}
def boundary : SHA256.State := ⟨{mid}⟩
def coreFrame := frame "core" octets

theorem labels_read : Identity.labels doc = some refs := by core_refl
theorem lines_aligned : observed.goals.map Goal.lines = observed.statements := by
  have valid := {alignment}
  simp only [formatted,Bool.and_eq_true,beq_iff_eq] at valid
  exact valid.2.symm

theorem rejoin (ls : List (List Char)) : String.join (ls.map String.ofList) =
    String.ofList ls.flatten := by
  rw [← String.toList_inj,String.toList_join,String.toList_ofList]
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.flatMap_cons,List.flatten_cons,String.toList_ofList,ih]

theorem utf8_chars (ls : List Char) : Identity.utf8 (String.ofList ls) =
    ls.flatMap String.utf8EncodeChar := by
  simp [Identity.utf8,String.toUTF8,String.toByteArray_ofList,List.utf8Encode]
theorem definitions_hash : tagged "definitions" (Identity.utf8 Identity.definitionBlock) =
    some refs.definitions := by decide +kernel
"""]
    goals = []
    rewrites = []
    printed = []
    for i, goal in enumerate(inventory["goals"]):
        statement = goal["statement"]
        raw_goal = base.identity.canonical({"definitions": manifest["definitions"], "prelude": d["prelude"],
                                            "rules": 2, "statement": statement})
        printed.append(f"(Goal{i}.goal.id,String.join Goal{i}.goal.lines)")
        parts.append(f"""
def msg{i} : String := {quote(statement)}
def chars{i} : List (List Char) :=
  {base.ARR("List.map Char.ofNat " + str(list(map(ord,s))) for s in statement.splitlines(True))}
def bytes{i} : Octets := {checked.chunks(raw_goal)}
theorem printed{i} : String.join Goal{i}.goal.lines = msg{i} := by
  have lines : Goal{i}.goal.lines = chars{i}.map String.ofList := by
    have e := congrArg (fun xs => (xs[{i}]?).getD []) lines_aligned
    have x : Goal{i}.goal.lines = (observed.statements[{i}]?).getD [] := e
    rw [x]
    rfl
  rw [lines,rejoin]
  rfl
theorem rendered{i} : Identity.goalPayload refs msg{i} = bytes{i} := by
  have eq : msg{i} = String.ofList chars{i}.flatten := by rfl
  rw [Identity.goalPayload,Identity.quoteBytes,eq,utf8_chars chars{i}.flatten]
  decide +kernel
theorem goal_hash{i} : Identity.goalIdentity refs Goal{i}.goal =
    (Goal{i}.goal.id,some proof{i}.digest) := by
  rw [Identity.goalIdentity,printed{i},rendered{i}]
  decide +kernel
""")
        goals.append(f"Identity.goalIdentity refs Goal{i}.goal")
        rewrites.append(f"goal_hash{i}")
    for j, (key, i) in enumerate(files):
        parts.append(f"""
theorem evidence_hash{j} : Identity.named ({quote(key)},proof{i}.bytes) = true := by decide +kernel
""")
    series = "rfl"
    for i in reversed(range(count)):
        series = f"(Bool.and_eq_true _ _ |>.mpr ⟨evidence_hash{i},{series}⟩)"
    parts.append(f"""
theorem original_text : observed.goals.map (fun g => (g.id,String.join g.lines)) = originalStatements := by
  change {base.ARR(printed)} = _
  rw [{','.join('printed'+str(i) for i in range(count))}]
  rfl

theorem all_goals : observed.goals.map (Identity.goalIdentity refs) =
    header.rows.map (fun r => (r.id,some r.goal)) := by
  change {base.ARR(goals)} = _
  rw [{','.join(rewrites)}]
  rfl

theorem all_files : files.all Identity.named = true := {series}

def baseBytes : Octets := {checked.chunks(base_payload)}
theorem ordered_base : Identity.basePayload refs header.rows = baseBytes := by decide +kernel
theorem base_hash : tagged "base" (Identity.basePayload refs header.rows) = some header.base := by
  rw [ordered_base]
  decide +kernel

theorem prelude_hash : tagged "prelude" preludeBytes = some refs.prelude := by decide +kernel

theorem front : chain SHA256.initial ((pad coreFrame).take (64*64)) = boundary :=
  by decide +kernel
theorem back : SHA256.output (chain boundary ((pad coreFrame).drop (64*64))) = header.core :=
  by decide +kernel
theorem core_hash : tagged "core" octets = some header.core :=
  SHA256.split (xs := coreFrame) (n := 64) (by decide +kernel) (by decide +kernel) front back

""")
    return "".join(parts)


IDENTITY = automatic.Replay("identity", "published", published.PIN, PIN, SHARED, PROOF,
                            EXERCISE, instance, AUDIT)


if __name__ == "__main__":
    automatic.main(__doc__, (automatic.AUTO, published.PUBLISHED, IDENTITY))
