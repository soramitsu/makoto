import HostLedgerSum
import HostArrayExamples

/-! Reduce closed comparisons on the two-account arrays and the associated
    sum applications. A failed reduction never proves a negative example.
    The finite array evaluator still checks all quantified bounds. -/
namespace Makoto.S1.HostReserve.VC.Package.Ledger.Decl
open Schema Raw Full Raw.Full.Goal ExampleGoals
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private abbrev Reform (a : Term) := {b : Term //
  ∀ [m : Meaning] (p : Schema.Program) (ρ : Valuation), Follows p m → recognized p = true →
    (a.holds p ρ ↔ b.holds p ρ)}

private def same : (a b : Term) → Reform (.bin .eq a b)
  | .node _ (.bool a) .nil, .node _ (.bool b) .nil =>
    ⟨.bin .eq (.int (if a then 1 else 0)) (.int (if b then 1 else 0)),by
      intro _ p ρ _ _
      cases a <;> cases b <;> simp [Image.int]⟩
  | .node _ .list (.cons (.int a) (.cons (.int b) .nil)),
    .node _ .list (.cons (.int x) (.cons (.int y) .nil)) =>
    ⟨.bin .and (.bin .eq (.int a) (.int x)) (.bin .eq (.int b) (.int y)),by
      intro _ p ρ _ _
      simp⟩
  | .app 0 (.cons (.node _ .list (.cons (.int a) (.cons (.int b) .nil))) .nil),
    .app 0 (.cons (.node _ .list (.cons (.int x) (.cons (.int y) .nil))) .nil) =>
    ⟨.bin .eq (.int (a+b)) (.int (x+y)),by
      intro _ p ρ eqs seen
      simp [Term.valApp,sumValue eqs seen]⟩
  | a,b => ⟨.bin .eq a b,by intros; rfl⟩

private def lower : Nat → (a : Term) → Reform a
  | 0,a => ⟨a,by intros; rfl⟩
  | n+1,.bin .and a b =>
    let ⟨x,ax⟩ := lower n a
    let ⟨y,by'⟩ := lower n b
    ⟨.bin .and x y,by intro _ p ρ h k; simp only [Term.holdsAnd,ax p ρ h k,by' p ρ h k]⟩
  | n+1,.bin .imp a b =>
    let ⟨x,ax⟩ := lower n a
    let ⟨y,by'⟩ := lower n b
    ⟨.bin .imp x y,by intro _ p ρ h k; simp only [Term.holdsImp,ax p ρ h k,by' p ρ h k]⟩
  | n+1,.bin .iff a b =>
    let ⟨x,ax⟩ := lower n a
    let ⟨y,by'⟩ := lower n b
    ⟨.bin .and (.bin .imp x y) (.bin .imp y x),by
      intro _ p ρ h k
      simp only [Term.holdsIff,Term.holdsAnd,Term.holdsImp,ax p ρ h k,by' p ρ h k]
      exact iff_iff_implies_and_implies⟩
  | n+1,.not a =>
    let ⟨x,ax⟩ := lower n a
    ⟨.not x,by intro _ p ρ h k; simp only [Term.holdsNot,ax p ρ h k]⟩
  | n+1,.all i t a =>
    let ⟨x,ax⟩ := lower n a
    ⟨.all i t x,by intro _ p ρ h k; simp only [Term.holdsAll,fun d => ax p d h k]⟩
  | _+1,.bin .ge a b => ⟨.bin .le b a,by intros; rfl⟩
  | _+1,.bin .eq a b => same a b
  | _+1,.bin .ne a b => ⟨.not (.bin .eq a b),by intros; rfl⟩
  | _+1,a => ⟨a,by intros; rfl⟩

def accepts (t : Term) := (ArrayExamples.evaluate 128 none (lower 128 t).val).any Subtype.val

def examples (p : Schema.Program) : Bool := recognized p &&
  p.examples.all fun e => (questions p e).any fun qs => qs.all accepts

theorem verified [m : Meaning] {p : Schema.Program} (eqs : Follows p m)
    (ok : examples p = true) : Scalar.Verified p := by
  intro e he
  obtain ⟨defs,all⟩ := Bool.and_eq_true_iff.mp ok
  have h := List.all_eq_true.mp all e he
  unfold questions at h
  cases made : ExampleGoals.plan p e with
  | none => simp [made] at h
  | some q =>
    simp only [made,Option.map_some,Option.any_some] at h
    refine ⟨q,rfl,fun ρ => ?_⟩
    rw [← Scalar.sign made,← ExampleGoals.meaning]
    intro t mem
    have yes := List.all_eq_true.mp h t mem
    rw [(lower 128 t).property p ρ eqs defs]
    cases result : ArrayExamples.evaluate 128 none (lower 128 t).val with
    | none => simp [accepts,result] at yes
    | some v =>
      exact (v.property p ρ (ArrayExamples.noBinding ρ)).mpr (by simpa [accepts,result] using yes)

end Makoto.S1.HostReserve.VC.Package.Ledger.Decl
