import CoreVCStatements

/-! Eliminate the admission and postcondition predicates for the live
fixture. Exercise the entire signed domain, including negative inputs, and
every pair of unsigned bytes on which the sum fits. -/
namespace Makoto.S1.CoreVC
open Bridge
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

theorem frame_one {f : Schema.Func} {k : Scalar} {x : Int}
    (at0 : slot f 0 = some k) (range : k.fits x) : Frame f (initial [x]) := by
  intro i v read
  cases i with
  | zero =>
    cases read
    exact ⟨k,at0,range⟩
  | succ i => simp [initial] at read

theorem frame_two {f : Schema.Func} {k : Scalar} {x y : Int}
    (at0 : slot f 0 = some k) (at1 : slot f 1 = some k)
    (rx : k.fits x) (ry : k.fits y) : Frame f (initial [x,y]) := by
  intro i v read
  cases i with
  | zero =>
    cases read
    exact ⟨k,at0,rx⟩
  | succ i =>
    cases i with
    | zero =>
      cases read
      exact ⟨k,at1,ry⟩
    | succ i => simp [initial] at read

namespace Sample
open Windows

/-- A typed, correctly printed inventory with the same declaration lists
and identities whose claims are all tautologies must still be rejected. -/
private def replacement : Inventory :=
  let goals := observed.goals.map fun g => { g with claim := .eq (.int 0) (.int 0) }
  ⟨2,goals,goals.map Goal.lines⟩

theorem substitute_claims :
    formatted replacement = true ∧ Valid replacement.goals ∧
      accepts prog 64 replacement = false := by
  refine ⟨by decide +kernel,?_,changed matched (by decide +kernel)⟩
  intro g mem
  obtain ⟨original,_,rfl⟩ := List.mem_map.mp mem
  intro ρ _ _
  rfl

def clip : Schema.Func := (prog.fns[5]?).get (by core_refl)
def offset : Schema.Func := (prog.fns[6]?).get (by core_refl)
def clipBody : Body := (body clip).get (by core_refl)
def offsetBody : Body := (body offset).get (by core_refl)

private theorem at_body {i : Nat} {f : Schema.Func} {b : Body}
    (atFn : prog.fns[i]? = some f) (localFn : 5 ≤ i) (nonEntry : (prog.entry == some i) = false)
    (present : body f = some b) :
    ∀ args, Admitted f b args → ∃ s v, ∀ m, 64 ≤ m → Returns f b args m s v := by
  have result := (via_statements prog projected).2 i f atFn
  simp only [if_neg (Nat.not_lt.mpr localFn),nonEntry,Bool.false_eq_true,if_false] at result
  obtain ⟨decoded,seen,all⟩ := result.2
  cases Option.some.inj (seen.symm.trans present)
  exact all

theorem clip_all (x : Int) (range : -2147483648 ≤ x ∧ x ≤ 2147483647) :
    ∃ s v, 0 ≤ v ∧ v ≤ 100 ∧ ∀ m, 64 ≤ m → Returns clip clipBody [x] m s v := by
  have adm : Admitted clip clipBody [x] := by
    refine ⟨by change 1 = clip.params.length; core_refl,frame_one (k := .num .I32) (by core_refl) range,?_⟩
    rw [show clipBody.pre = [] by core_refl]
    simp [TrueAt]
  obtain ⟨s,v,all⟩ := at_body (i := 5) (by core_refl) (by decide) (by core_refl)
    (by core_refl) [x] adm
  have truth := (all 64 (Nat.le_refl _)).2.2.2.1
  have eq : clipBody.post = [.bin .ge .result (.lit 0),.bin .le .result (.lit 100)] := by core_refl
  rw [eq] at truth
  simp [TrueAt,eval,compute] at truth
  exact ⟨s,v,truth.1,truth.2,all⟩

theorem offset_all (x y : Int) (rx : 0 ≤ x ∧ x ≤ 255) (ry : 0 ≤ y ∧ y ≤ 255)
    (bound : x+y ≤ 255) :
    ∃ s, ∀ m, 64 ≤ m → Returns offset offsetBody [x,y] m s (x+y) := by
  have adm : Admitted offset offsetBody [x,y] := by
    refine ⟨by change 2 = offset.params.length; core_refl,frame_two (k := .num .U8) (by core_refl) (by core_refl) rx ry,?_⟩
    rw [show offsetBody.pre = [.bin .le (.bin .add (.localVar 0) (.localVar 1)) (.lit 255)]
      by core_refl]
    simp [TrueAt,eval,compute,initial,bound]
  obtain ⟨s,v,all⟩ := at_body (i := 6) (by core_refl) (by decide) (by core_refl)
    (by core_refl) [x,y] adm
  obtain ⟨_,_,_,truth,_,same⟩ := all 64 (Nat.le_refl _)
  have arity : offset.params.length = 2 := by core_refl
  have read0 := same 0 (by rw [arity]; decide)
  have read1 := same 1 (by rw [arity]; decide)
  rw [show offsetBody.post = [.bin .eq .result (.bin .add (.localVar 0) (.localVar 1))]
    by core_refl] at truth
  simp [TrueAt,eval,compute,read0,read1,initial] at truth
  rw [← truth]
  exact ⟨s,all⟩

end Sample
end Makoto.S1.CoreVC
