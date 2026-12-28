import ProductRules

/-!
Reconstruct the canonical receipt from the expected identity, the rule's
selector and the actual weights. In the cases route the only component is
polynomial. Each full archived branch has to give the same host arguments
as the corresponding signed rows used by the soundness proof.
-/
namespace Makoto.S1.Raw.Full.Goal.Cert.Product
open Schema NativeProof
open NativeProof.EvidenceReplay (Matrix Weights Expected)
set_option autoImplicit false
set_option maxHeartbeats 4000000

def wire (r : Rule) (x : Expected) (ws : List Weights) : EvidenceReplay.Cert :=
  match r with
  | .entry .. | .post .. => ⟨x,.sliced,[],[],[],ws,false⟩
  | .outer .. => ⟨x,.cases,[.polynomial],[],[],ws,false⟩
  | .inner .. => ⟨x,.polynomial,[],[],[],ws,false⟩

/-- Compare all three vectors in order. Zero-weight rows may be omitted
    only by the audited host function that constructs the checker call. -/
def sameCalls : List Matrix → List Matrix → List Weights → Bool
  | [], [], [] => true
  | m::ms,b::bs,w::ws =>
    decide (HostMatrixSource.build m w = HostMatrixSource.build b (unitWeights b)) &&
      sameCalls ms bs ws
  | _,_,_ => false

def checked (bs : List Matrix) : Bool :=
  bs.all fun b => MixedReceipt.invoke Steps.checker 16384 b (unitWeights b)

/-- The witness determines no operator, binder identity, fact or coefficient. -/
def replay (r : Rule) (x : Expected) (ms : List Matrix) (bytes : Bytes) (q : Question) : Bool :=
  match EvidenceRead.read bytes with
  | none => false
  | some c =>
    decide (EvidenceWire.canonical (wire r x c.weights) = some bytes) &&
      sameCalls ms r.branches c.weights && fits r q && checked r.branches

theorem replayed [Meaning] {r : Rule} {x : Expected} {ms : List Matrix} {bytes : Bytes} {q : Question}
    (ok : replay r x ms bytes q = true) : q.Holds 8 := by
  unfold replay at ok
  split at ok
  · contradiction
  · simp only [Bool.and_eq_true] at ok
    exact established ok.1.2 (List.all_eq_true.mp ok.2)

def covers (r : Rule) (c : Certificate) (ms : List Matrix) (g : Obligation) : Bool :=
  match question c.ids (fun _ => true) 8 g with
  | none => false
  | some q => replay r c.expected ms c.bytes q

theorem certified [Meaning] {p : Program} {r : Rule} {c : Certificate} {ms : List Matrix} {g : Obligation}
    (ok : covers r c ms g = true) : g.Valid p := by
  unfold covers at ok
  split at ok
  · contradiction
  · rename_i q made
    exact transfers made (replayed ok)

/-- The invocation on the full archived matrix has the same verdict. -/
theorem invoked {ms bs : List Matrix} {ws : List Weights}
    (same : sameCalls ms bs ws = true) (good : checked bs = true) :
    ms.length = ws.length ∧
    ∀ m w, (m,w) ∈ ms.zip ws → MixedReceipt.invoke Steps.checker 16384 m w = true := by
  induction ms generalizing bs ws with
  | nil =>
    cases bs <;> cases ws <;> first | contradiction | simp
  | cons m ms ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      cases ws with
      | nil => contradiction
      | cons w ws =>
        simp only [sameCalls,Bool.and_eq_true,decide_eq_true_eq] at same
        simp only [checked,List.all_cons,Bool.and_eq_true] at good
        obtain ⟨len,rest⟩ := ih same.2 good.2
        refine ⟨by simp [len],?_⟩
        intro a v inside
        rcases List.mem_cons.mp inside with head | tail
        · cases head
          unfold MixedReceipt.invoke
          rw [same.1]
          exact good.1
        · exact rest a v tail

theorem accepted {r : Rule} {x : Expected} {ms : List Matrix} {bytes : Bytes} {q : Question}
    {ws : List Weights} (base : x.base.length = 32) (goal : x.goal.length = 32)
    (enc : EvidenceWire.canonical (wire r x ws) = some bytes)
    (same : sameCalls ms r.branches ws = true) (applies : fits r q = true)
    (good : checked r.branches = true) : replay r x ms bytes q = true := by
  have read := EvidenceRoundtrip.read_canonical (wire r x ws) _ (by cases r <;> exact base)
    (by cases r <;> exact goal) enc
  have weights : (wire r x ws).weights = ws := by cases r <;> rfl
  simp [replay,read,weights,enc,same,applies,good]

#print axioms certified
#print axioms invoked
#print axioms accepted

end Makoto.S1.Raw.Full.Goal.Cert.Product
