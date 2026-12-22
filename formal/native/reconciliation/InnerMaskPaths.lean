import InnerMaskTransfer

namespace NiuePay.InnerMasks
open ExecutionReplies ExecutionWrites InnerPaths InnerRequests
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {σ : Type}

/-- Both exceptional guards and the actual helper result participate in
this decision. The earlier guard always has priority. -/
def outcome (m : Machine σ) (s : Store σ) (d : Decoder) : Value :=
  match guardFault m s d.prior with
  | some f => .error f
  | none => sourceValue (args d.mode m.lengths.word)

theorem transfer (m : Machine σ) (h : Handlers σ) (s : Store σ) (d : Decoder)
    (link : Linked d) :
    source (machine m h d) (actual d).early s = onSource s (outcome m s d) ∧
    generated (machine m h d) (actual d).early ⟨s,none⟩ = onC s (outcome m s d) := by
  rw [link.2]
  have first := prior_paths (machine m h d) s d.prior [last d]
  have done := last_action m h s d link
  have stable : guardFault (machine m h d) s d.prior = guardFault m s d.prior := by
    suffices ∀ ps, guardFault (machine m h d) s ps = guardFault m s ps from this _
    intro ps
    induction ps with
    | nil => rfl
    | cons a b ih =>
      cases a
      rw [guardFault,guardFault,ih]
      rfl
  rw [stable,done.1,done.2] at first
  cases g : guardFault m s d.prior <;> simp [outcome,g,onSource,onC] at first ⊢ <;> exact first

def decision (out : InnerLengths.Exit) : Value → Decision
  | .error f => .exception f
  | .ok _ => .out out

theorem both (m : Machine σ) (h : Handlers σ) (s : Store σ) (d : Decoder)
    (link : Linked d) (out : InnerLengths.Exit) (c : Bool) :
    follow (machine m h d) (actual d) c out s = (s,decision out (outcome m s d)) := by
  obtain ⟨left,right⟩ := transfer m h s d link
  have checks : (actual d).checks = [] := by rw [link.2]
  unfold follow
  rw [left,right,checks]
  cases c <;> cases out <;> cases outcome m s d <;> rfl

theorem normal (m : Machine σ) (s : Store σ) (d : Decoder) (x y : Nat) :
    outcome m s d = .ok (x,y) ↔
    guardFault m s d.prior = none ∧ result (args d.mode m.lengths.word) = .pair x y := by
  unfold outcome
  rw [← result_eq]
  cases guardFault m s d.prior with
  | some f => simp
  | none =>
    cases sourceValue (args d.mode m.lengths.word) with
    | ok v => cases v; simp [project]
    | error f => cases f <;> simp [project]

theorem at_call (m : Machine σ) (h : Handlers σ) (s t : Store σ) (d : Decoder)
    (link : Linked d) (out : InnerLengths.Exit) (c : Bool) (i : Nat)
    (hit : follow (machine m h d) (actual d) c out s = (t,.out (.call i))) :
    t = s ∧ out = .call i ∧ Normal d.mode m.lengths.word ∧
    ∃ x y, outcome m s d = .ok (x,y) ∧
      ∀ (b : Bank) (fp : BitVec 64),
        answer b fp "first_bitmasks" (args d.mode m.lengths.word) = some x ∧
        answer b fp "second_bitmasks" (args d.mode m.lengths.word) = some y := by
  rw [both m h s d link] at hit
  cases eq : outcome m s d with
  | error f => simp [eq,decision] at hit
  | ok v =>
    obtain ⟨x,y⟩ := v
    simp [eq,decision] at hit
    have actual := ((normal m s d x y).mp eq).2
    exact ⟨hit.1.symm,hit.2,⟨x,y,actual⟩,x,y,rfl,fun b fp => pair b fp _ _ _ actual⟩

theorem exception (m : Machine σ) (h : Handlers σ) (s : Store σ) (d : Decoder)
    (link : Linked d) (f : Fault) (fail : outcome m s d = .error f)
    (out : InnerLengths.Exit) (c : Bool) :
    follow (machine m h d) (actual d) c out s = (s,.exception f) := by
  rw [both m h s d link,fail]
  rfl

#print axioms transfer
#print axioms both
#print axioms normal
#print axioms at_call
#print axioms exception
end NiuePay.InnerMasks
