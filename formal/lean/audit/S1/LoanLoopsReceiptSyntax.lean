import LoanLoopsReceipt

/-! Capture the source substring of the very term elaborated as a
proposition. The two original inventories are fixed, trusted proof
sources. The front end here is for generating closed applications. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

structure Claim where
  id : String
  statement : String
  proposition : Prop

open Lean Elab Term in
elab "publishedClaim% " name:str " {" stmt:term "}" : term => do
  let some first := stmt.raw.getPos? | throwError "missing statement start"
  let some last := stmt.raw.getTailPos? | throwError "missing statement end"
  let text := String.Pos.Raw.extract (← getFileMap).source first last
  let formula ← elabTermEnsuringType stmt (mkSort .zero)
  return mkApp3 (mkConst ``Claim.mk) (mkStrLit name.getString) (mkStrLit text) formula

def Claim.pair (a : Claim) := (a.id,a.statement)

def All : List Claim → Prop
  | [] => True
  | [a] => a.proposition
  | a :: b :: xs => a.proposition ∧ All (b :: xs)

theorem member {items : List Claim} (valid : All items) (a : Claim) (mem : a ∈ items) :
    a.proposition := by
  induction items with
  | nil => contradiction
  | cons x xs prev =>
    cases xs with
    | nil =>
      have eq := List.mem_singleton.mp mem
      exact eq.symm ▸ valid
    | cons y ys =>
      rcases List.mem_cons.mp mem with rfl|rest
      · exact valid.1
      · exact prev valid.2 rest

def Recorded (t : Index) (items : List Claim) :=
  t.stream.input.statements = items.map Claim.pair ∧
  ∀ i, i < t.manifest.rows.length → ∃ need a, AtRow t need i ∧ items[i]? = some a ∧
    a.id = need.id ∧ a.proposition ∧
    ∃ key file raw c, t.manifest.rows[i]? = some (a.id,key,file) ∧
      t.stream.input.statements[i]? = some a.pair ∧ t.stream.input.evidence[i]? = some raw ∧
      t.certs[i]? = some c ∧ Identity.hash "goal" (Identity.goal t.manifest a.statement) = some key ∧
      Identity.hash "evidence" raw = some file ∧ EvidenceRead.read raw = some c ∧
      EvidenceWire.canonical c = some raw ∧ c.id = a.id ∧ Identity.spell c.goal = key ∧
      Identity.spell c.base = t.manifest.base ∧ allowed (selected c) = true

theorem record {label : String} {p : Schema.Program} {r : Report} {t : Index}
    {lo hi : List Claim} (issued : Indexed label t p r)
    (exactText : t.stream.input.statements = (lo ++ hi).map Claim.pair)
    (valid : All lo ∧ All hi) : Recorded t (lo ++ hi) := by
  refine ⟨exactText,?_⟩
  intro i bound
  obtain ⟨need,row⟩ := (total issued).2.1 i bound
  obtain ⟨statement,key,file,raw,c,h1,h2,h3,h4,h5,rest⟩ := named row
  have atStatement := h2
  rw [exactText,List.getElem?_map] at h2
  obtain ⟨a,atGoal,pair⟩ := Option.map_eq_some_iff.mp h2
  obtain ⟨id,text⟩ := Prod.mk.inj pair
  have proof : a.proposition := by
    rcases List.mem_append.mp (List.mem_of_getElem? atGoal) with left|right
    · exact member valid.1 a left
    · exact member valid.2 a right
  refine ⟨need,a,row,atGoal,id,proof,key,file,raw,c,?_,?_,h3,h4,?_,?_⟩
  · rw [id]
    exact h1
  · rw [pair]
    exact atStatement
  · rw [text]
    exact h5
  · rw [id]
    exact rest

#print axioms member
#print axioms record
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
