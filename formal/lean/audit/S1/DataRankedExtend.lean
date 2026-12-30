import DataRankedScan

/-! Extend a fixed set of equation values by well-founded recursion
    on the remaining declarations. Relative uniqueness needs agreement
    only at the fixed declarations, whose values need not be unique. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Extend
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def Free (p : Program) (fixed : Nat → Bool) (r : Order) : Prop :=
  ∀ {i f}, p.specFns[i]? = some f → fixed i = false → ∀ {xs M N}, Agree p r M N i xs →
    @mean M p (.given f xs) f.body = @mean N p (.given f xs) f.body

def Holds (p : Program) (fixed : Nat → Bool) (M : Meaning) : Prop :=
  ∀ i f xs, p.specFns[i]? = some f → fixed i = true →
    @Meaning.value M i xs = @mean M p (.given f xs) f.body ∧
    (@Meaning.truth M i xs ↔ (@mean M p (.given f xs) f.body).yes)

noncomputable def result (p : Program) (fixed : Nat → Bool) (b : Meaning) (r : Order)
    (i : Nat) (xs : List Image) : Image :=
  if fixed i then @Meaning.value b i xs
  else match p.specFns[i]? with
  | none => .unit
  | some f =>
    let call := fun j ys => if _h : Earlier p r j ys i xs then result p fixed b r j ys else Image.unit
    let truth := fun j ys => if fixed j then @Meaning.truth b j ys else (call j ys).yes
    @mean ⟨call,truth⟩ p (.given f xs) f.body
termination_by (r.level i,r.measure i xs)
decreasing_by
  rcases _h.2 with h | ⟨eq,h⟩
  · exact Prod.Lex.left _ _ h
  · rw [eq]; exact Prod.Lex.right _ h

@[reducible] noncomputable def model (p : Program) (fixed : Nat → Bool)
    (b : Meaning) (r : Order) : Meaning :=
  ⟨result p fixed b r,fun i xs =>
    if fixed i then @Meaning.truth b i xs else (result p fixed b r i xs).yes⟩

variable {p : Program} {fixed : Nat → Bool} {b M N : Meaning} {r : Order} {u : Plan}

theorem same (p : Program) (fixed : Nat → Bool) (b : Meaning) (r : Order) :
    Same (model p fixed b r) b fixed := by
  intro i hit
  constructor
  · funext xs
    change result _ _ _ _ _ _ = _
    rw [result,if_pos hit]
  · funext xs
    change (if fixed i then @Meaning.truth b i xs else (result p fixed b r i xs).yes) = _
    rw [if_pos hit]

def rest (fixed : Nat → Bool) (i : Nat) : Bool := !fixed i

theorem solved (later : Free p fixed r) (b : Meaning) :
    Holds p (rest fixed) (model p fixed b r) := by
  intro i f xs atFn hit
  have given : fixed i = false := by simpa [rest] using hit
  have step : result p fixed b r i xs = @mean (model p fixed b r) p (.given f xs) f.body := by
    rw [result,if_neg (by simp [given]),atFn]
    apply later atFn given
    intro j ys lt
    simp only [dif_pos lt]
    exact ⟨rfl,rfl⟩
  refine ⟨step,?_⟩
  change (if fixed i then @Meaning.truth b i xs else (result p fixed b r i xs).yes) ↔ _
  rw [if_neg (by simp [given])]
  exact iff_of_eq (congrArg Image.yes step)

theorem complete (later : Free p fixed r) :
    Follows p (model p fixed b r) ↔ Holds p fixed (model p fixed b r) := by
  constructor
  · exact fun all i f xs hit _ => all i f xs hit
  intro valid i f xs hit
  cases given : fixed i with
  | true => exact valid i f xs hit given
  | false => exact solved later b i f xs hit (by simp [rest,given])

theorem follows (later : Free p fixed r)
    (prior : ∀ m, Same m b fixed → Holds p fixed m) :
    Follows p (model p fixed b r) :=
  (complete later).mpr (prior _ (same _ _ _ _))

theorem uniqueRest (later : Free p fixed r) (base : Same M N fixed)
    (a : Holds p (rest fixed) M) (b : Holds p (rest fixed) N)
    (i : Nat) (xs : List Image) (bound : i < p.specFns.length) :
    @Meaning.value M i xs = @Meaning.value N i xs ∧
    @Meaning.truth M i xs = @Meaning.truth N i xs := by
  cases choice : fixed i with
  | true =>
    obtain ⟨values,truth⟩ := base _ choice
    exact ⟨congrFun values _,congrFun truth _⟩
  | false =>
    have atFn : p.specFns[i]? = some p.specFns[i] := List.getElem?_eq_getElem bound
    have agreeing : Agree p r M N i xs := fun j ys lt => uniqueRest later base a b j ys lt.1
    have eq := later atFn choice agreeing
    have taken : rest fixed i = true := by simp [rest,choice]
    exact ⟨(a _ _ _ atFn taken).1.trans (eq.trans (b _ _ _ atFn taken).1.symm),
      propext ((a _ _ _ atFn taken).2.trans ((iff_of_eq (congrArg Image.yes eq)).trans (b _ _ _ atFn taken).2.symm))⟩
termination_by (r.level i,r.measure i xs)
decreasing_by
  rcases lt.2 with h | ⟨eq,h⟩
  · exact Prod.Lex.left _ _ h
  · rw [eq]; exact Prod.Lex.right _ h

theorem unique (later : Free p fixed r) (base : Same M N fixed)
    (a : Follows p M) (b : Follows p N)
    (i : Nat) (xs : List Image) (bound : i < p.specFns.length) :
    @Meaning.value M i xs = @Meaning.value N i xs ∧
    @Meaning.truth M i xs = @Meaning.truth N i xs :=
  uniqueRest later base (fun i f xs hit _ => a i f xs hit)
    (fun i f xs hit _ => b i f xs hit) i xs bound

def scanRest (p : Program) (fixed : Nat → Bool) (u : Plan) : Bool :=
  p.specFns.zipIdx.all fun (f,i) => fixed i || scan p u i false f.body

theorem scanned (ok : scanRest p fixed u = true) : Free p fixed (u.rank p) := by
  intro i f found outside xs M N h
  have row := List.all_eq_true.mp ok (f,i) (List.mem_zipIdx_iff_getElem?.mpr found)
  have checked : scan p u i false f.body = true :=
    (Bool.or_eq_true_iff.mp row).resolve_left (by simp [outside])
  exact h.scanMean found checked

#print axioms same
#print axioms solved
#print axioms complete
#print axioms uniqueRest
#print axioms follows
#print axioms unique
#print axioms scanned
end Makoto.S1.Raw.Full.Goal.Ranked.Extend
