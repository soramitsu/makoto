import DataRankedCalls

/-! A comparison can establish positivity on either branch of a
    conditional. The fact can be used by any number of calls under
    that branch, including inside nested guards. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def threshold (yes : Bool) (n : Int) : SpecBinOp → Bool
  | .Le => !yes && decide (0 ≤ n)
  | .Lt => !yes && decide (0 < n)
  | .Gt => yes && decide (0 ≤ n)
  | .Ge => yes && decide (0 < n)
  | _ => false

def guarded (key : Nat) (yes : Bool) : Spec → Bool
  | ⟨.Binary op ⟨.Local x,.MathInt,_⟩ ⟨.Int d,.MathInt,_⟩,.Bool,_⟩ =>
    x == key && threshold yes (d.toInt?.getD 0) op
  | _ => false

variable {p : Program} {u : Plan} {M N : Meaning} {i j : Nat} {xs : List Image}
    {v : View} {armed yes : Bool} {e : Spec} {key : Nat}

theorem positive (guardedPath : armed || guarded key yes e)
    (priorPos : armed → 0 < (v.cur key).num)
    (test : (@mean M p v e).yes ↔ yes = true) :
    0 < (v.cur key).num := by
  rcases Bool.or_eq_true_iff.mp guardedPath with old | new
  · exact priorPos old
  unfold guarded at new
  split at new <;> try contradiction
  rename_i op x _ d _ _
  obtain ⟨same,ok⟩ := Bool.and_eq_true_iff.mp new
  have eq := eq_of_beq same
  subst key
  cases op <;> cases yes <;> simp [threshold] at ok
  all_goals
    simp [mean,meanBinary,intOp,compared,Image.numInt,judgedYes] at test
    omega

def scan (p : Program) (u : Plan) (i : Nat) (armed : Bool) : Spec → Bool
  | ⟨.If c a b,_,_⟩ => scan p u i armed c &&
      scan p u i (armed || guarded (u.key i) true c) a &&
      scan p u i (armed || guarded (u.key i) false c) b
  | ⟨.Call j args,_,_⟩ => (prior p u i j && saysAll (prior p u i) args) ||
      (armed && descends p u i j args)
  | ⟨.Lift a,_,_⟩ | ⟨.Not a,_,_⟩ | ⟨.Neg a,_,_⟩ | ⟨.Some a,_,_⟩
  | ⟨.Field a _,_,_⟩ | ⟨.SeqLen a,_,_⟩ | ⟨.View a,_,_⟩ => scan p u i armed a
  | ⟨.Binary _ a b,_,_⟩ | ⟨.SeqPush a b,_,_⟩ | ⟨.SeqConcat a b,_,_⟩
  | ⟨.SeqIndex a b,_,_⟩ => scan p u i armed a && scan p u i armed b
  | ⟨.SeqUpdate a b c,_,_⟩ | ⟨.SeqSubrange a b c,_,_⟩ =>
    scan p u i armed a && scan p u i armed b && scan p u i armed c
  | e => says (prior p u i) e

def recognized (p : Program) (u : Plan) : Bool :=
  p.specFns.zipIdx.all fun (f,i) => scan p u i false f.body

theorem Agree.scanMean (h : Agree p (u.rank p) M N i xs)
    (size : (u.rank p).measure i xs = (v.cur (u.key i)).num.toNat)
    {armed : Bool} (pos : armed → 0 < (v.cur (u.key i)).num)
    (e : Spec) (ok : scan p u i armed e = true) : @mean M p v e = @mean N p v e := by
  unfold scan at ok
  split at ok
  · rename_i c a b _ _
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨cond,yes⟩,no⟩ := ok
    have same := Agree.scanMean h size pos _ cond
    change either (@mean M p v c).yes (@mean M p v a) (@mean M p v b) =
      either (@mean N p v c).yes (@mean N p v a) (@mean N p v b)
    rw [same]
    unfold either
    split
    · rename_i t
      exact Agree.scanMean h size (fun g => positive (M := N) (p := p) g pos (by simpa using t)) _ yes
    · rename_i t
      exact Agree.scanMean h size (fun g => positive (M := N) (p := p) g pos (by simpa using t)) _ no
  · rcases Bool.or_eq_true_iff.mp ok with before | down
    · exact h.priorSame.mean _ v before
    · obtain ⟨armed,step⟩ := Bool.and_eq_true_iff.mp down
      exact h.descending step (pos armed) size _ _
  all_goals first
    | exact h.priorSame.mean _ v ok
    | simp only [Bool.and_eq_true] at ok
      simp only [mean,Agree.scanMean h size pos _ ok.1.1,Agree.scanMean h size pos _ ok.1.2,Agree.scanMean h size pos _ ok.2]
    | simp only [Bool.and_eq_true] at ok
      simp only [mean,Agree.scanMean h size pos _ ok.1,Agree.scanMean h size pos _ ok.2]
    | simp only [mean,Agree.scanMean h size pos _ ok]
termination_by sizeOf e

theorem controlled (ok : recognized p u = true) : Controlled p (u.rank p) := by
  intro i f found xs M N h
  have checked : scan p u i false f.body = true :=
    List.all_eq_true.mp ok (f,i) (List.mem_zipIdx_iff_getElem?.mpr found)
  exact h.scanMean (by simp [Plan.rank,found]) (by simp) _ checked

theorem existsMeaning (ok : recognized p u = true) : ∃ m, Follows p m :=
  ⟨_,follows (controlled ok)⟩

#print axioms positive
#print axioms controlled
#print axioms existsMeaning
end Makoto.S1.Raw.Full.Goal.Ranked
