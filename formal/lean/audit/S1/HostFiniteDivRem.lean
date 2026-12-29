import HostFiniteDivReturns

/-! Require a result contract on the call and a chain of two copies.
    The expected Option is computed for the literal arguments taken
    from the obligation. A different value or sign fails the check. -/
namespace Makoto.S1.HostReserve.VC.Package.DivRem
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

instance (n d : Int) : Decidable (legal n d) := by unfold legal; infer_instance

def answer (a : Part) (n d : Int) : Term :=
  if legal n d then present (.int (a.result n d)) else absent

def trial (a : Part) (n d : Int) : Rule :=
  ⟨[(0,opt)],[contract a (.int n) (.int d) (r 0),(r 1).eq (r 0),(r 2).eq (r 1)],
    (r 2).eq (answer a n d)⟩

variable {p : Schema.Program} {g : Obligation} {bytes : List UInt8}

theorem trialValid [Meaning] (law : Equations) (a : Part) (n d : Int) :
    (trial a n d).Valid p := by
  intro ρ typed facts
  have ty : Fit p false opt ((r 0).val p ρ) := typed 0 opt (by simp [trial])
  change Facts p ρ [contract a (.int n) (.int d) (r 0),(r 1).eq (r 0),(r 2).eq (r 1)] at facts
  simp only [splitFacts,Term.holdsEq] at facts
  obtain ⟨post,one,two,_⟩ := facts
  change (r 2).val p ρ = (answer a n d).val p ρ
  rw [two,one]
  generalize hold : (r 0).val p ρ = result at ty ⊢
  cases ty with
  | none =>
    have no := (noneContract (x := .int n) (y := .int d) law a hold
      (n := n) (d := d) rfl rfl).mp post
    rw [answer,if_neg no]
    rfl
  | some =>
    obtain ⟨yes,rfl⟩ := (someContract (x := .int n) (y := .int d) law a hold
      (n := n) (d := d) rfl rfl).mp post
    rw [answer,if_pos yes]
    rfl

def rules : List Rule := [wide,nonzero,safeQ,safeR,zeroQ,minQ,successQ,postR]

theorem known [Meaning] (law : Equations) : ∀ u ∈ rules, u.Valid p := by
  intro u mem
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact widen
  · exact guarded law
  · exact safeQuot
  · exact safeRem
  · exact zeroQuot law
  · exact minQuot law
  · exact goodQuot law
  · exact goodRem law

def literal (g : Obligation) : Term → Bool
  | .pick _ _ _ _ (.bin .and (.app _ (.cons (.int n) (.cons (.int d) _))) _) _ =>
    (trial .quotient n d).matches g || (trial .remainder n d).matches g
  | _ => false

def accepts (p : Schema.Program) (g : Obligation) : Bool :=
  recognized p && (rules.any (·.matches g) || g.hyps.any (literal g))

theorem valid [m : Meaning] (eqs : Follows p m) (ok : accepts p g = true) : g.Valid p := by
  simp only [accepts,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true] at ok
  have law := equations eqs ok.1
  rcases ok.2 with ⟨u,mem,yes⟩ | ⟨h,_,hit⟩
  · exact Rule.sound (known law _ mem) yes
  unfold literal at hit
  split at hit <;> try contradiction
  rcases Bool.or_eq_true_iff.mp hit with q | r
  · exact Rule.sound (trialValid law _ _ _) q
  · exact Rule.sound (trialValid law _ _ _) r

def rule : Derived.Rule := ⟨accepts,fun eqs ok => valid eqs ok⟩
def verify (bytes : List UInt8) := Derived.verify rule id bytes

theorem fromBytes (ok : verify bytes = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧ (∃ m, Follows p m) ∧
    ∀ m, Follows p m → ∀ next, @AllGoals m p next ∧ @Correct m p next :=
  Derived.fromBytes ok

#print axioms fromBytes
end Makoto.S1.HostReserve.VC.Package.DivRem
