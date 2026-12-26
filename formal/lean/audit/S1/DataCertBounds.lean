import DataCertRun
import audit.NativeProof.RawBoundFacts

/-!
Replay a bounds certificate against a question of the S1 obligation generator.
The constant contradiction is checked only after interval inference proves
the original claim, either unconditionally or using one actual premise.
The direct and bounds replays share the same certificate data and checker.
-/
namespace Makoto.S1.Raw.Full.Goal.Cert.Bounds
open Schema NativeProof
open NativeProof.RawGround (Raw)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable [Meaning]

/-- These are the only two shapes used by the single-fact interval checker.
    The checker also establishes that the literal is zero and the variable is
    a declared integer. The position refers to the retained premises. -/
def slot (q : Question) (i : Nat) : Option Raw :=
  match q.premises[i]? with
  | some (.infixOp .ge (.var x) (.int n)) => some (.infixOp .ge (.var x) (.int n))
  | some (.infixOp .le (.int n) (.var x)) => some (.infixOp .le (.int n) (.var x))
  | _ => none

/-- The premise checker uses one more level of evaluation than the claim
    checker. Two levels suffice for a comparison of a variable and a literal.
    No premise of any other shape can be supplied here. -/
theorem slot_true {q : Question} {d i : Nat} {env : RawGround.Env}
    (hyps : ∀ p ∈ q.premises, raws (d+2) p env = some (.p true)) :
    ∀ p, slot q i = some p → raws (d+3) p env = some (.p true) := by
  intro p hit
  unfold slot at hit
  split at hit
  · rename_i x n found
    cases hit
    exact hyps _ (List.mem_of_getElem? found)
  · rename_i n x found
    cases hit
    exact hyps _ (List.mem_of_getElem? found)
  · contradiction

variable (k : DirectAffineGoal.Kernel)

/-- The evidence supplies neither the raw claim nor the selected premise.
    Both come from the question. A depth below two is insufficient even for
    a comparison of two literals. -/
def replay (c : Certificate) (fact : Option Nat) (q : Question) : Option Unit :=
  match c.depth with
  | 0 | 1 => none
  | d+2 =>
    match fact with
    | none => BoundsReceipt.replay q.decls q.premises.length q.claim (d+1)
        k c.kernelFuel EvidenceRead.read c.expected c.bytes
    | some i => RawBoundFacts.replay q.decls q.premises.length i (slot q i) q.claim (d+1)
        k c.kernelFuel EvidenceRead.read c.expected c.bytes

theorem replayed {c : Certificate} {q : Question} {fact : Option Nat}
    (ok : replay k c fact q = some ()) : q.Holds c.depth := by
  unfold replay at ok
  match h : c.depth with
  | 0 | 1 => rw [h] at ok; contradiction
  | d+2 =>
    rw [h] at ok
    intro rho typed hyps
    cases fact with
    | none => exact BoundsReceipt.checked_bytes _ _ _ _ k _ _ _ _ ok rho typed
    | some i =>
      exact RawBoundFacts.checked_bytes _ _ _ _ _ _ k _ _ _ _ ok rho typed
        (slot_true (i := i) (q := q) hyps)

/-- A hint selects a replay but has no authority to change the selector in
    the bytes. The two replay procedures enforce their own selectors. -/
inductive Evidence where
  | direct (c : Certificate)
  | bounds (c : Certificate) (fact : Option Nat)

def covers : Evidence → Obligation → Bool
  | .direct c, g => c.covers k g
  | .bounds c fact, g =>
    match question c.ids c.keep c.depth g with
    | some q => decide (replay k c fact q = some ())
    | none => false

variable {p : Program} {f : Func} {fid : Nat} {args : List Value} {b : Budget} {n : Nat}
  {gs : List Obligation} {bytes : List UInt8} {cs : List Evidence}

theorem certified {e : Evidence} {g : Obligation} (ok : covers k e g = true) : g.Valid p := by
  cases e with
  | direct c => exact Cert.certified ok
  | bounds c fact =>
    simp only [covers] at ok
    split at ok
    · rename_i q made
      exact transfers made (replayed k (of_decide_eq_true ok))
    · contradiction

/-- Both lists must end together. No obligation may be skipped. -/
def coversAll : List Evidence → List Obligation → Bool
  | [], [] => true
  | c::cs, g::gs => covers k c g && coversAll cs gs
  | _, _ => false

theorem settledAll (ok : coversAll k cs gs = true) : ∀ g ∈ gs, Settled k p g := by
  induction gs generalizing cs with
  | nil => simp
  | cons g gs ih =>
    cases cs with
    | nil => cases ok
    | cons c cs =>
      simp only [coversAll, Bool.and_eq_true] at ok
      intro x inside
      rcases List.mem_cons.mp inside with rfl | inside
      · exact .proof (certified k ok.1)
      · exact ih ok.2 x inside

/-- Attached evidence for all obligations may mix the two selectors. -/
theorem run {code : Block} (read : decode bytes = some p) (ok : Static.accepts p = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (made : goals p f = some gs)
    (covered : coversAll k cs gs = true) (good : Static.Admissible p f args) (pre : Requires p f args) :
    (∃ out, entry bytes fid args b n = .success out ∧ Promises p f args out.memory out.value ∧ Ensures p fid args b n out) ∨
      ∃ i ticks, entry bytes fid args b n = .rejected .limit i ticks :=
  certifiedRun read ok index body made (fun g inside _ => settledAll k covered g inside) good pre

theorem total {code : Block} (read : decode bytes = some p) (ok : Static.accepts p = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (made : goals p f = some gs)
    (covered : coversAll k cs gs = true) (finite : f.mayDiverge = false)
    (good : Static.Admissible p f args) (pre : Requires p f args) :
    ∃ steps, ∀ b : Budget, 0 < b.depth → steps ≤ b.steps → ∀ n, rank b (⟨Raw.start machine fid code,[],0⟩ : Config Window) < n →
      ∃ out, entry bytes fid args b n = .success out ∧ Promises p f args out.memory out.value ∧ Ensures p fid args b n out :=
  certifiedTotal read ok index body made (settledAll k covered) finite good pre

#print axioms replayed
#print axioms certified
#print axioms run
#print axioms total
end Makoto.S1.Raw.Full.Goal.Cert.Bounds
