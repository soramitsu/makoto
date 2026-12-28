import HostWorkspaceEq
import HostArrayExamples

/-! Evaluate the generated example questions under the two decoded workspace
    equations. Only nonnegative bounded literal applications are evaluated.
    Unsupported subformulas stay open, including inside negated examples. -/
namespace Makoto.S1.Raw.Full.Goal.WorkspaceExamples
open Schema ExampleGoals WorkspaceModel
set_option autoImplicit false
set_option maxHeartbeats 2000000

private def result : Nat → Image → Int
  | 0,s => add8 (read8 s 0).num 1
  | n+1,s =>
    add8 (add8 (read8 s (n+1)).num (result n (write8 s (n+1)))) (add8 (n+1) 1)

private theorem computed [Meaning] (eqs : Equations) (i : Nat) (s : Image) :
    Meaning.value 1 [s,.int i] = .int (result i s) := by
  induction i generalizing s with
  | zero => exact eqs.base s
  | succ n ih =>
    have ne : Image.int (↑(n+1 : Nat)) ≠ Image.int 0 := by
      intro eq
      have : (↑(n+1 : Nat) : Int) = 0 := congrArg Image.num eq
      omega
    rw [eqs.step s _ ne]
    simp only [Image.numInt,show (↑(n+1 : Nat) : Int) = ↑n + 1 by omega,Int.add_sub_cancel,ih,eqs.add,result]

private def literal : (a : Term) → Option {xs : List Image //
    ∀ [Meaning] (p : Schema.Program) (ρ : Valuation), (a.val p ρ).children = xs}
  | .nil => some ⟨[],by intro _ p ρ; rfl⟩
  | .cons (.int z) rest => do
    let ⟨xs,ok⟩ ← literal rest
    return ⟨.int z :: xs,by intro _ p ρ; simp [ok]⟩
  | _ => none

private def application (i : Nat) (args : Term) : Option {z : Int //
    ∀ [Meaning] (p : Schema.Program) (ρ : Valuation), Equations →
      (Term.app i args).val p ρ = .int z} :=
  match i,args with
  | 0,.cons (.int a) (.cons (.int b) .nil) =>
    some ⟨add8 a b,by
      intro _ p ρ eqs
      simp [Term.valApp,eqs.add]⟩
  | 1,.cons (.node _ .list a) (.cons (.int j) .nil) => do
    if h : 0 ≤ j ∧ j ≤ 64 then
      let ⟨xs,ok⟩ ← literal a
      return ⟨result j.toNat (.node .list xs),by
        intro _ p ρ eqs
        simp only [Term.valApp,Term.valCons,Term.valNode,Term.valInt,Term.valNil,
          Image.childrenNode,ok]
        simpa only [Int.toNat_of_nonneg h.1] using computed eqs j.toNat (.node .list xs)⟩
    else none
  | _,_ => none

private abbrev Answer (a : Term) := {b : Bool //
  ∀ [Meaning] (p : Schema.Program) (ρ : Valuation), Equations → (a.holds p ρ ↔ b = true)}

private def evaluate : Nat → (a : Term) → Option (Answer a)
  | 0,_ => none
  | n+1,.not a => do
    let ⟨x,ax⟩ ← evaluate n a
    return ⟨!x,by intro _ p ρ eqs; simp [ax p ρ eqs]⟩
  | n+1,.bin .and a b => do
    let ⟨x,ax⟩ ← evaluate n a
    let ⟨y,by'⟩ ← evaluate n b
    return ⟨x && y,by intro _ p ρ eqs; simp [ax p ρ eqs,by' p ρ eqs]⟩
  | _+1,.bin .eq (.int z) (.app i args) => do
    let ⟨k,ok⟩ ← application i args
    return ⟨decide (z = k),by
      intro _ p ρ eqs
      simp [ok p ρ eqs,Image.int]⟩
  | _+1,a => do
    let ⟨x,ok⟩ ← ArrayExamples.evaluate 128 none a
    return ⟨x,by intro _ p ρ _; exact ok p ρ (ArrayExamples.noBinding ρ)⟩

def accepts (t : Term) := (evaluate 128 t).any Subtype.val

def check (p : Schema.Program) (e : Schema.Example) : Bool :=
  (questions p e).any fun qs => qs.all accepts

def declarations (p : Schema.Program) : Bool :=
  recognized p && p.lemmas.isEmpty && p.examples.all (check p)

theorem verified [m : Meaning] {p : Schema.Program} (eqs : Follows p m)
    (ok : declarations p = true) : Scalar.Verified p := by
  intro e he
  obtain ⟨⟨defs,_⟩,all⟩ := (show (recognized p = true ∧ p.lemmas.isEmpty = true) ∧
    p.examples.all (check p) = true from by simpa only [declarations,Bool.and_eq_true] using ok)
  have h := List.all_eq_true.mp all e he
  unfold check questions at h
  cases made : ExampleGoals.plan p e with
  | none => simp [made] at h
  | some q =>
    simp only [made,Option.map_some,Option.any_some] at h
    refine ⟨q,rfl,fun ρ => ?_⟩
    rw [← Scalar.sign made,← ExampleGoals.meaning]
    intro t mem
    have yes := List.all_eq_true.mp h t mem
    cases result : evaluate 128 t with
    | none => simp [accepts,result] at yes
    | some v =>
      exact (v.property p ρ (Body.equations defs eqs)).mpr (by simpa [accepts,result] using yes)

end Makoto.S1.Raw.Full.Goal.WorkspaceExamples
