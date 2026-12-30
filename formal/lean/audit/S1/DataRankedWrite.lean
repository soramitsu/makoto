import DataRankedPosition

/-! Write to the previous result, possibly under extra let
    bindings. Every write to the empty list returns the empty list,
    independently of the new element, its index and the other lets. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Countdown
open Schema
open FiniteChain (Args)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def blank := Image.node .list []

theorem blankWrite (i : Int) (x : Image) :
    Image.node .list (replace blank.children i x) = blank := by
  unfold replace
  split <;> rfl

def writes (key : Nat) : Spec → Bool
  | ⟨.Bound j,_,_⟩ => key == j
  | ⟨.SeqUpdate a _ _,_,_⟩ => writes key a
  | ⟨.Let b a e,_,_⟩ =>
    (key != b.id && writes key e) || (writes key a && writes b.id e)
  | _ => false

variable {p : Program} {M N : Meaning} {f : SpecFn} {key i : Nat} {k : Position} {e : Spec}

theorem stable (ok : writes key e = true) (v : View) (prev : v.bound key = blank) :
    @mean M p v e = blank := by
  fun_induction writes key e generalizing v
  case case1 key _ _ _ =>
    rw [beq_iff_eq] at ok
    subst key
    rw [mean,prev]
  case case2 _ _ _ _ _ ih =>
    simp only [mean,ih ok v prev,blankWrite]
  case case3 key b _ _ _ _ ih jh kh =>
    simp only [mean]
    rcases Bool.or_eq_true_iff.mp ok with keep | move
    · obtain ⟨neq,rest⟩ := Bool.and_eq_true_iff.mp keep
      have diff : key ≠ b.id := by simpa using neq
      apply ih rest
      simp [View.bind,diff,prev]
    · obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp move
      apply kh rest
      simp [View.bind,jh first v prev]
  case case4 => contradiction

inductive Tail where
  | bind (id : Nat) (body : Spec)
  | direct (atIndex elem : Spec)

def Tail.allowed (prior : Nat → Bool) : Tail → Bool
  | .bind j body => writes j body && says prior body
  | .direct ix elem => says prior ix && says prior elem

noncomputable def Tail.apply (p : Program) (b : Meaning) (v : View) (t : Tail) (y : Image) : Image :=
  match t with
  | .bind j body => @mean b p (v.bind j y) body
  | .direct ix elem =>
    .node .list (replace y.children (@mean b p v ix).num (@mean b p v elem))

variable {prior : Nat → Bool} {t : Tail}

theorem stays (ok : t.allowed prior = true) (p : Program) (M : Meaning) (v : View) :
    t.apply p M v blank = blank := by
  cases t with
  | bind id body => exact stable (Bool.and_eq_true_iff.mp ok).1 _ (by simp [View.bind])
  | direct ix elem => exact blankWrite _ _

def branch (i : Nat) : Spec → Option (Position × Tail)
  | ⟨.Let b a body,_,_⟩ => (call i a).map (fun k => (k,.bind b.id body))
  | ⟨.SeqUpdate a ix elem,_,_⟩ => (call i a).map (fun k => (k,.direct ix elem))
  | _ => none

theorem step (ok : branch i e = some (k,t)) (fp : f.params = k.params)
    (can : t.allowed prior = true) (same : Same M N prior) (xs : Args) :
    @mean M p (.given f xs) e = t.apply p N (.given f xs) (@Meaning.value M i (k.next xs)) := by
  unfold branch at ok
  split at ok <;> try contradiction
  all_goals
    obtain ⟨j,found,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    simp only [mean,descend found fp,Tail.apply]
  · exact same.mean _ _ (Bool.and_eq_true_iff.mp can).2
  · obtain ⟨atIx,element⟩ := Bool.and_eq_true_iff.mp can
    rw [same.mean _ _ atIx,same.mean _ _ element]

#print axioms blankWrite
#print axioms stable
#print axioms stays
#print axioms step
end Makoto.S1.Raw.Full.Goal.Ranked.Countdown
