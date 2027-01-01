import audit.NativeProof.ContextImplicationSource
import audit.NativeProof.DirectFormulaRaw

namespace NativeProof.ContextImplication

/-- The proposition interpreter reads the operands of an implication in the
same environment as the enclosing premise. Other terms have arbitrary meanings. -/
def Interprets (parts : α → Option (Op × α × α)) (holds : α → Prop) : Prop :=
  ∀ h p q, parts h = some (.imp, p, q) → holds h → holds p → holds q

def AllHold (holds : α → Prop) (ts : List α) : Prop := ∀ t ∈ ts, holds t

theorem step_sound [DecidableEq α] (parts : α → Option (Op × α × α))
    (holds : α → Prop) (interp : Interprets parts holds) (seen : AllHold holds known)
    (premise : holds h) (added : extendStep parts known h = some (k, f)) :
    holds k ∧ holds f := by
  unfold extendStep at added
  split at added
  next a b matchParts =>
    split at added
    next member =>
      cases added
      have sound := interp h a _ matchParts premise (seen a member.1)
      exact ⟨sound, sound⟩
    next => contradiction
  next => contradiction

theorem scan_sound [DecidableEq α] (parts : α → Option (Op × α × α))
    (holds : α → Prop) (interp : Interprets parts holds) (hyps known : List α) (used : Nat)
    (premises : AllHold holds hyps) (seen : AllHold holds known) :
    AllHold holds (scan parts known used hyps) := by
  induction hyps generalizing known used with
  | nil => simp [AllHold, scan]
  | cons h hs ih =>
    have first := premises h (by simp)
    have rest : AllHold holds hs := fun t m => premises t (by simp [m])
    simp only [scan]
    split
    next => exact ih _ _ rest seen
    next k f result =>
      obtain ⟨hk, hf⟩ := step_sound parts holds interp seen first result
      intro t member
      rcases List.mem_cons.mp member with rfl | tail
      · exact hf
      split at tail
      next => contradiction
      next =>
        apply ih (k :: known) (used + 1) rest _ t tail
        intro x mx
        rcases List.mem_cons.mp mx with rfl | old
        · exact hk
        · exact seen x old

/-- Every original valuation satisfying the ordered input also satisfies its
extension, including facts enabled earlier in this scan and both cap exits. -/
theorem extend_sound [DecidableEq α] (parts : α → Option (Op × α × α))
    (holds : α → Prop) (interp : Interprets parts holds) (hyps : List α)
    (premises : AllHold holds hyps) : AllHold holds (extend parts hyps) := by
  unfold extend
  split
  · exact premises
  · intro t member
    rcases List.mem_append.mp member with old | new
    · exact premises t old
    · exact scan_sound parts holds interp hyps hyps _ premises premises t new

theorem sequent_transfer [DecidableEq α] (parts : α → Option (Op × α × α))
    (holds : α → Prop) (interp : Interprets parts holds) (hyps : List α) (claim : α)
    (nextPass : AllHold holds (extend parts hyps) → holds claim) :
    AllHold holds hyps → holds claim := fun h => nextPass (extend_sound parts holds interp hyps h)

open RawGround

def rawParts : Raw → Option (Op × Raw × Raw)
  | .infixOp .imp a b => some (.imp, a, b)
  | .infixOp .and a b => some (.conj, a, b)
  | .infixOp .or a b => some (.disj, a, b)
  | _ => none

/-- A source proposition evaluates to true at every sufficiently large
recursion budget, with its lexical environment held fixed. -/
def sourceTrue (ρ : Env) (t : Raw) : Prop :=
  ∃ n, ∀ f ≥ n, DirectFormula.original f t ρ = some (.p true)

private theorem raw_arrow (ρ : Env) (a b : Raw)
    (whole : sourceTrue ρ (.infixOp .imp a b)) (left : sourceTrue ρ a) : sourceTrue ρ b := by
  obtain ⟨n, hw⟩ := whole
  obtain ⟨m, hp⟩ := left
  refine ⟨max n m, ?_⟩
  intro f hi
  have result := hw (f + 1) (by omega)
  change (DirectFormula.original f a ρ).bind (fun x =>
    match early .imp x with
    | some v => some v
    | none => (DirectFormula.original f b ρ).bind
        (fun y => combine (evaluator sourceInstruction) .imp x y)) = some (.p true) at result
  rw [hp f (by omega)] at result
  change (DirectFormula.original f b ρ).bind
    (fun v => sourceInstruction (decode .implies [.p true, v])) = some (.p true) at result
  cases hb : DirectFormula.original f b ρ with
  | none => simp [hb] at result
  | some v =>
    rw [hb] at result
    cases v <;> simp_all [decode, sourceInstruction]

theorem raw_interprets (ρ : Env) : Interprets rawParts (sourceTrue ρ) := by
  intro h p q parts
  cases h <;> simp only [rawParts] at parts <;> try contradiction
  rename_i op a b
  cases op <;> simp at parts
  obtain ⟨rfl, rfl⟩ := parts
  exact raw_arrow ρ _ _

noncomputable def rawExtend (hyps : List Raw) : List Raw := by
  classical
  exact extend rawParts hyps

/-- Apply the bounded pass of `np_context.mkt` to an ordered raw sequent. For each source
environment, eventual truth of every original hypothesis supplies all the
hypotheses needed by the continuation. -/
theorem raw_transfer (ρ : Env) (hyps : List Raw) (claim : Raw)
    (nextPass : AllHold (sourceTrue ρ) (rawExtend hyps) → sourceTrue ρ claim) :
    AllHold (sourceTrue ρ) hyps → sourceTrue ρ claim := by
  classical
  exact sequent_transfer rawParts (sourceTrue ρ) (raw_interprets ρ) hyps claim nextPass

private def controlParts : Nat → Option (Op × Nat × Nat)
  | 3 => some (.imp, 0, 1)
  | 4 => some (.imp, 1, 2)
  | _ => none

/-- The observed conjunction of membership and fresh insertion supports chains
in source order, skips duplicates and stops after exactly one remaining slot. -/
theorem control :
    extend controlParts [0, 3, 4, 3] = [0, 3, 4, 3, 1, 2] ∧
    extend controlParts [0, 4, 3] = [0, 4, 3, 1] ∧
    scan controlParts [0] 127 [3, 4] = [1] ∧
    extend controlParts [3, 4] = [3, 4] := by decide

end NativeProof.ContextImplication
