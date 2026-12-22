import audit.NativeProof.ReceiptIdentity
import audit.NativeProof.EvidencePreparation
import audit.NativeProof.AxiomCheck

/-! Rules-2 identity uses the original printed statement. Preparations
preserve both the statement identity and the replay base. -/
namespace NativeProof.ServiceReceipt
open EvidenceReplay EvidenceWire EvidencePreparation
open ReceiptIdentity (Entry Inventory tagged baseBytes)

def goalBytes (prelude definitions : Bytes) (statement : String) : Bytes :=
  (obj [member "definitions" (hashString definitions), member "prelude" (hashString prelude),
        member "rules" "2", member "statement" (quoted statement)]).toUTF8.data.toList

def collect (hash : Bytes → Bytes) (kernel prelude definitions : Bytes) (entries : List Entry) : Inventory :=
  let p := tagged hash "prelude" prelude
  let d := tagged hash "definitions" definitions
  let goals := entries.map fun (name,s) => (name, tagged hash "goal" (goalBytes p d s))
  ⟨p,d,goals,tagged hash "base" (baseBytes kernel p d goals)⟩

def expected (inventory : Inventory) (position : Nat) : Option Expected := do
  let (name,goal) ← inventory.goals[position]?
  return ⟨EvidenceSource.profile4,inventory.base,name,goal⟩

theorem original_at (hash : Bytes → Bytes) (kernel prelude definitions : Bytes) (entries : List Entry)
    (position : Nat) (e : Expected)
    (h : expected (collect hash kernel prelude definitions entries) position = some e) :
    ∃ statement, entries[position]? = some (e.id,statement) ∧
      e.profile = EvidenceSource.profile4 ∧
      e.goal = tagged hash "goal" (goalBytes (tagged hash "prelude" prelude)
        (tagged hash "definitions" definitions) statement) ∧
      e.base = (collect hash kernel prelude definitions entries).base := by
  cases atPos : entries[position]? with
  | none => simp [expected,collect,List.getElem?_map,atPos] at h
  | some entry =>
    obtain ⟨name,s⟩ := entry
    simp [expected,collect,List.getElem?_map,atPos] at h
    subst e
    exact ⟨s,rfl,rfl,rfl,rfl⟩

theorem accepted (hash : Bytes → Bytes) (kernel prelude definitions : Bytes) (entries : List Entry)
    (i : Nat) (e : Expected) (h : expected (collect hash kernel prelude definitions entries) i = some e)
    (read : Bytes → Option Cert) (p : Prepare G) (route : Regenerate G)
    (invoke : Matrix → Weights → Bool) (g : G) (bytes : Bytes)
    (ok : replay read p route invoke e g bytes = some ()) :
    ∃ c : Cert, ∃ s m goal bs, entries[i]? = some (c.id,s) ∧
      c.goal = tagged hash "goal" (goalBytes (tagged hash "prelude" prelude)
        (tagged hash "definitions" definitions) s) ∧
      c.base = (collect hash kernel prelude definitions entries).base ∧
      select EvidenceSource.profile4 c.profile c.prepared = some m ∧
      (p.contractCases g = true → m = .contracts) ∧
      (p.contractModels g = true → m = .models) ∧
      (lifted c = true → m = .big_integers) ∧
      target p g m = some goal ∧
      Accepted read canonical route invoke {e with profile := c.profile} goal bytes c bs := by
  obtain ⟨s,atPos,version,statement,inventory⟩ := original_at _ _ _ _ _ _ _ h
  obtain ⟨c,m,goal,bs,mode,prepared,casesGuard,modelsGuard,products,base,id,digest,checked⟩ := routed _ _ _ _ _ _ _ ok
  rw [version] at mode
  exact ⟨c,s,m,goal,bs,by rw [id,atPos],digest.trans statement,base.trans inventory,mode,
    casesGuard version,modelsGuard version,products,prepared,checked⟩

end NativeProof.ServiceReceipt

run_cmd
  checkNativeProofAxioms `NativeProof.EvidencePreparation.authorized
  checkNativeProofAxioms `NativeProof.EvidencePreparation.finite_route
  checkNativeProofAxioms `NativeProof.EvidencePreparation.model_route
  checkNativeProofAxioms `NativeProof.EvidencePreparation.ordinary_route
  checkNativeProofAxioms `NativeProof.EvidencePreparation.symbolic_route
  checkNativeProofAxioms `NativeProof.EvidencePreparation.conflicting_routes
  checkNativeProofAxioms `NativeProof.ServiceReceipt.original_at
  checkNativeProofAxioms `NativeProof.ServiceReceipt.accepted
