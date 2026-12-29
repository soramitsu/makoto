import DataRankedCountdown

/-! Identify the exact Core argument reconstructed by the recursive
    call. The last parameter counts down while earlier parameters
    stay unchanged. The limit can be a literal or a preceding local. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Countdown
open Schema FiniteChain Digits
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

inductive Position where
  | second | third | fourth

def Position.key : Position → Nat
  | .second => 1 | .third => 2 | .fourth => 3

def Position.params : Position → List Nat
  | .second => [0,1] | .third => [0,1,2] | .fourth => [0,1,2,3]

def Position.put (k : Position) (xs : Args) (j : Int) : Args :=
  match k with
  | .second => [arg xs 0,.int j]
  | .third => [arg xs 0,arg xs 1,.int j]
  | .fourth => [arg xs 0,arg xs 1,arg xs 2,.int j]

def Position.next (k : Position) (xs : Args) : Args := k.put xs ((arg xs k.key).num-1)

theorem Position.get (k : Position) (xs : Args) :
    arg (k.next xs) k.key = .int ((arg xs k.key).num-1) := by cases k <;> rfl

variable {p : Program} {M : Meaning} {f : SpecFn} {i : Nat} {k : Position} {e : Spec}

theorem current (fp : f.params = k.params) (xs : Args) :
    (View.given f xs).cur k.key = arg xs k.key := by
  cases k with
  | second => exact (given2 fp xs).2
  | third => exact (given3 fp xs).2.2
  | fourth => exact (Interval.given4 fp xs).2.2.2

def limit (k : Position) : Spec → Option (Args → Image)
  | ⟨.Int s,_,_⟩ => some (fun _ => .int (s.toInt?.getD 0))
  | ⟨.Local 1,_,_⟩ => if k.key > 1 then some (fun xs => arg xs 1) else none
  | _ => none

theorem stop {endAt : Args → Image} (ok : limit k e = some endAt)
    (fp : f.params = k.params) (xs : Args) :
    @mean M p (.given f xs) e = endAt xs ∧ endAt (k.next xs) = endAt xs := by
  unfold limit at ok
  split at ok
  · cases ok
    exact ⟨by rw [mean],rfl⟩
  · cases k with
    | second => contradiction
    | third =>
      cases ok
      exact ⟨by rw [mean]; exact (given3 fp xs).2.1,rfl⟩
    | fourth =>
      cases ok
      exact ⟨by rw [mean]; exact (Interval.given4 fp xs).2.1,rfl⟩
  · contradiction

def call (i : Nat) : Spec → Option Position
  | ⟨.Call j [⟨.Local 0,_,_⟩,
      ⟨.Binary .Sub ⟨.Local 1,_,_⟩ ⟨.Int "1",_,_⟩,.MathInt,_⟩],.Array _ _,_⟩ =>
    if i == j then some .second else none
  | ⟨.Call j [⟨.Local 0,_,_⟩,⟨.Local 1,_,_⟩,
      ⟨.Binary .Sub ⟨.Local 2,_,_⟩ ⟨.Int "1",_,_⟩,.MathInt,_⟩],.Array _ _,_⟩ =>
    if i == j then some .third else none
  | ⟨.Call j [⟨.Local 0,_,_⟩,⟨.Local 1,_,_⟩,⟨.Local 2,_,_⟩,
      ⟨.Binary .Sub ⟨.Local 3,_,_⟩ ⟨.Int "1",_,_⟩,.MathInt,_⟩],.Array _ _,_⟩ =>
    if i == j then some .fourth else none
  | _ => none

theorem descend (ok : call i e = some k) (fp : f.params = k.params) (xs : Args) :
    @mean M p (.given f xs) e = @Meaning.value M i (k.next xs) := by
  have arr (t : Ty) (n : Nat) : isBool p (.Array t n) = false := rfl
  unfold call at ok
  split at ok <;> try contradiction
  all_goals
    split at ok <;> try contradiction
    rename_i eq
    rw [beq_iff_eq] at eq
    subst i
    cases ok
  · obtain ⟨a,b⟩ := given2 fp xs
    simp only [mean,means,meanBinary,arr,Bool.false_eq_true,if_false,one,Option.getD_some,a,b]
    rfl
  · obtain ⟨a,b,c⟩ := given3 fp xs
    simp only [mean,means,meanBinary,arr,Bool.false_eq_true,if_false,one,Option.getD_some,a,b,c]
    rfl
  · obtain ⟨a,b,c,d⟩ := Interval.given4 fp xs
    simp only [mean,means,meanBinary,arr,Bool.false_eq_true,if_false,one,Option.getD_some,a,b,c,d]
    rfl

#print axioms Position.get
#print axioms current
#print axioms stop
#print axioms descend
end Makoto.S1.Raw.Full.Goal.Ranked.Countdown
