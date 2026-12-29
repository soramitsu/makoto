import DataRankedMeaning

/-! Check calls by looking up the callee's selected parameter in
    the actual argument list. The caller and callee need not use the
    same local number, arity or parameter position. Boolean and
    value calls use the same test. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Plan where
  level : Nat → Nat
  key : Nat → Nat

def Plan.rank (u : Plan) (p : Program) : Order :=
  ⟨u.level,fun i xs =>
    match p.specFns[i]? with
    | some f => ((View.given f xs).cur (u.key i)).num.toNat
    | none => 0⟩

def prior (p : Program) (u : Plan) (i j : Nat) : Bool :=
  decide (j < p.specFns.length ∧ u.level j < u.level i)

def decrement (key : Nat) : Spec → Bool
  | ⟨.Binary .Sub ⟨.Local x,.MathInt,_⟩ ⟨.Int d,.MathInt,_⟩,.MathInt,_⟩ =>
    x == key && decide (0 < d.toInt?.getD 0)
  | _ => false

def descends (p : Program) (u : Plan) (i j : Nat) (args : List Spec) : Bool :=
  u.level j == u.level i && saysAll (prior p u i) args &&
    (p.specFns[j]?).any fun g => ((g.params.zip args).lookup (u.key j)).any (decrement (u.key i))

variable {p : Program} {u : Plan} {M N : Meaning} {i j : Nat} {xs : List Image}
    {v : View} {args : List Spec} {e : Spec} {key : Nat}

theorem Agree.priorSame (h : Agree p (u.rank p) M N i xs) : Same M N (prior p u i) := by
  intro j yes
  obtain ⟨inside,lt⟩ := of_decide_eq_true yes
  have smaller : ∀ ys, Earlier p (u.rank p) j ys i xs := fun _ => ⟨inside,.inl lt⟩
  exact ⟨funext fun ys => (h _ ys (smaller ys)).1,funext fun ys => (h _ ys (smaller ys)).2⟩

theorem lookup (keys : List Nat) (ok : (keys.zip args).lookup key = some e) :
    (keys.zip (@means M p v args)).lookup key = some (@mean M p v e) := by
  induction keys generalizing args with
  | nil => simp at ok
  | cons k ks ih =>
    cases args with
    | nil => simp at ok
    | cons a rest =>
      by_cases eq : key = k
      · subst k
        simp at ok
        subst e
        simp [means]
      · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq] at ok
        simp [means,List.lookup_cons,beq_eq_false_iff_ne.mpr eq,ih ok]

theorem decreases (ok : decrement key e = true) (pos : 0 < (v.cur key).num) :
    (@mean M p v e).num.toNat < (v.cur key).num.toNat := by
  unfold decrement at ok
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨rfl,lt⟩ := ok
  have sub : ∀ a b : Image, meanBinary .Sub false a b = .int (a.num - b.num) := fun _ _ => rfl
  have math : isBool p .MathInt = false := rfl
  simp only [mean,math,sub,Image.numInt]
  omega

theorem earlier (ok : descends p u i j args = true) (pos : 0 < (v.cur (u.key i)).num)
    (size : (u.rank p).measure i xs = (v.cur (u.key i)).num.toNat) :
    Earlier p (u.rank p) j (@means M p v args) i xs := by
  simp only [descends,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true] at ok
  obtain ⟨⟨level,_⟩,g,callee,e,found,dec⟩ := ok
  refine ⟨(List.getElem?_eq_some_iff.mp callee).choose,.inr ⟨level,?_⟩⟩
  rw [size]
  simp only [Plan.rank,callee,View.given,lookup _ found,Option.getD_some]
  exact decreases dec pos

theorem Agree.descending (h : Agree p (u.rank p) M N i xs)
    (ok : descends p u i j args = true) (pos : 0 < (v.cur (u.key i)).num)
    (size : (u.rank p).measure i xs = (v.cur (u.key i)).num.toNat) (ty : Ty) (sp : Span) :
    @mean M p v ⟨.Call j args,ty,sp⟩ = @mean N p v ⟨.Call j args,ty,sp⟩ := by
  have small := h _ _ (earlier (M := N) ok pos size)
  have lower := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  simp only [mean,h.priorSame.means args v lower,small.1,small.2]

#print axioms earlier
#print axioms Agree.descending
end Makoto.S1.Raw.Full.Goal.Ranked
