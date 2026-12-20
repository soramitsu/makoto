import ChainFacts

/-! Use only facts available before each range check. The three
nonemptiness rows then refer to the aliases bound by those checks. -/
namespace Makoto.S1.Chain
open Projection
open Cross (Vars Facts test someTest lengthEq array less asNum dec rank bounds part required)

variable {ρ : Env} {s : Cursor} {g : Call} {gs : List Call} {vs : Vars} {hs : Facts}
  {sizes : Nat → Nat} {l r i j a hi : Nat}

theorem tests_iff : Valid (tests j i r hi vs hs) ↔
    ∀ τ, Holds τ hs → τ.ints i ≤ ↑hi ∧ (hi : Int) ≤ ↑(τ.lists r).length := by
  simp only [tests,valid_cons,valid_nil,and_true,Row.valid,row,E.eval,Makoto.Seq.len]
  exact ⟨fun h τ t => ⟨h.1 τ t,h.2 τ t⟩,fun h => ⟨fun τ t => (h τ t).1,fun τ t => (h τ t).2⟩⟩

theorem tests_valid (lim : l ≤ hi ∧ hi ≤ sizes a)
    (pre : ∀ τ, Holds τ hs → (τ.lists r).length = sizes a ∧ τ.ints i < ↑l) :
    Valid (tests j i r hi vs hs) := by
  apply tests_iff.mpr
  intro τ h
  obtain ⟨len,lt⟩ := pre τ h
  omega

theorem nonempty (lim : l ≤ hi) (lt : ρ.ints i < ↑l)
    (h : Holds ρ (bounds r a (.iv i) (.num hi))) :
    (required r a).eval ρ 0 := by
  obtain ⟨⟨lo,w⟩,⟨up,_⟩,_,size⟩ := Cross.bounds_iff.mp h
  change ρ.ints a = ρ.ints i at lo
  change ρ.ints (a+1) = ↑hi at up
  apply (Cross.required_iff w.1 size).mpr
  omega

def Ready (sizes : Nat → Nat) (s : Cursor) (l : Nat) (hs : Facts) :=
  ∀ τ, Holds τ hs → Lengths τ sizes s.root ∧ τ.ints s.idx < ↑l

theorem rows_valid (ord : g.Ordered) (fit : g.Fits sizes l) (pre : Ready sizes s l hs) :
    Valid (s.rows g vs hs) := by
  obtain ⟨oa,ob,oc,_⟩ := ord
  obtain ⟨la,lb,lc⟩ := fit
  simp only [Cursor.rows,ArrayCall.valid_append,valid_cons,valid_nil,and_true]
  refine ⟨⟨⟨tests_valid la ?_,tests_valid lb ?_⟩,tests_valid lc ?_⟩,?_,?_,?_⟩
  · intro τ h
    obtain ⟨len,lt⟩ := pre τ (holds_append.mp h).1
    exact ⟨len _ oa,lt⟩
  · intro τ h
    obtain ⟨len,lt⟩ := pre τ (holds_append.mp (holds_append.mp h).1).1
    exact ⟨len _ ob,lt⟩
  · intro τ h
    obtain ⟨len,lt⟩ := pre τ (holds_append.mp (holds_append.mp (holds_append.mp h).1).1).1
    exact ⟨len _ oc,lt⟩
  all_goals
    intro τ h
    obtain ⟨prior,ranges⟩ := holds_append.mp h
    have lt := (pre τ (holds_append.mp prior).1).2
    simp only [Cursor.ranges,holds_append] at ranges
  · exact nonempty la.1 lt ranges.1.1
  · exact nonempty lb.1 lt ranges.1.2
  · exact nonempty lc.1 lt ranges.2

theorem emit_valid (ord : ∀ g ∈ gs, g.Bounded) (fit : ∀ g ∈ gs, g.Fits sizes l)
    (pre : Ready sizes s l hs) : Valid (emit s gs vs hs) := by
  induction gs generalizing s vs hs with
  | nil => exact valid_nil
  | cons g gs ih =>
    simp only [List.forall_mem_cons] at ord fit
    refine ArrayCall.valid_append.mpr ⟨rows_valid ord.1.1 fit.1 pre,ih ord.2 fit.2 ?_⟩
    intro τ h
    obtain ⟨before,after⟩ := holds_append.mp h
    obtain ⟨len,small⟩ := pre τ before
    exact ⟨after_lengths len after,small⟩

end Makoto.S1.Chain
