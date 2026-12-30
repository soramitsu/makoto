import DataRankedFrame

/-! A two-argument recurrence may branch on the result of the
    recursive call. Both branches return bounded machine values. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.FiniteChain
open Schema
open Digits (arg)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def call2 (i : Nat) : Spec → Bool
  | ⟨.Call j [⟨.Local 0,_,_⟩,
       ⟨.Binary .Sub ⟨.Local 1,_,_⟩ ⟨.Int "1",_,_⟩,.MathInt,_⟩],.Int .U16,_⟩ => i == j
  | _ => false

def literal (i : Nat) : Spec → Option (Nat × Spec)
  | ⟨.If ⟨.Binary .Eq ⟨.Local 1,.MathInt,_⟩ ⟨.Int "0",_,_⟩,.Bool,_⟩ ⟨.Local 0,_,_⟩
      ⟨.Let b a t,_,_⟩,.Int .U16,_⟩ =>
    if call2 i a && closed t && bounded16 t then some (b.id,t) else none
  | _ => none

def readLiteral (i : Nat) (f : SpecFn) : Option (Nat × Spec) :=
  if f.params = [0,1] then literal i f.body else none

def put2 (xs : Args) (i : Int) : Args := [arg xs 0,.int i]

noncomputable def cursor2 (p : Program) (f : SpecFn) (id : Nat) (t : Spec)
    (ok : bounded16 t = true) : Cursor where
  index := fun xs => arg xs 1
  put := put2
  zero := fun xs => arg xs 0
  combine := fun xs y => @mean empty p ((View.given f xs).bind id y) t
  finite := fun _ => ⟨words 16,fun _ => range16 ok⟩
  get := fun _ _ => rfl
  set := fun _ _ _ => rfl

variable {p : Program} {M : Meaning} {i id : Nat} {f : SpecFn} {e t : Spec}

theorem given2 (fp : f.params = [0,1]) (xs : Args) :
    (View.given f xs).cur 0 = arg xs 0 ∧ (View.given f xs).cur 1 = arg xs 1 := by
  match xs with
  | [] | [_] | _::_::_ => simp [View.given,fp,arg,List.lookup_cons]

theorem recur2 (hit : f.params = [0,1]) (ok : call2 i e = true) (xs : Args) :
    @mean M p (.given f xs) e = @Meaning.value M i (put2 xs ((arg xs 1).num-1)) := by
  unfold call2 at ok
  split at ok <;> try contradiction
  rw [eq_of_beq ok]
  have word : isBool p (.Int .U16) = false := rfl
  obtain ⟨a,b⟩ := given2 hit xs
  simp only [mean,means,word,Bool.false_eq_true,if_false,a,b,one,Option.getD_some]
  rfl

theorem finite2 (ok : readLiteral i f = some (id,t)) : bounded16 t = true := by
  unfold readLiteral at ok
  split at ok <;> try contradiction
  generalize f.body = raw at ok
  unfold literal at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i valid
  cases ok
  exact (Bool.and_eq_true_iff.mp valid).2

theorem equation2 (ok : readLiteral i f = some (id,t)) (xs : Args) :
    @mean M p (.given f xs) f.body =
      (cursor2 p f id t (finite2 ok)).body (@Meaning.value M i) xs := by
  have bound := finite2 ok
  suffices goal : @mean M p (.given f xs) f.body =
      (cursor2 p f id t bound).body (@Meaning.value M i) xs from goal
  unfold readLiteral at ok
  split at ok <;> try contradiction
  rename_i fp
  generalize f.body = raw at ok ⊢
  unfold literal at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i valid
  cases ok
  obtain ⟨call,tail⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1
  obtain ⟨init,index⟩ := given2 fp xs
  simp only [mean,meanBinary,math,zero,index,init,Option.getD_some,
    Bool.false_eq_true,if_false,judgedYes,recur2 fp call xs,stable tail M p]
  simp only [either,Cursor.body,cursor2]
  split <;> rfl

#print axioms recur2
#print axioms finite2
#print axioms equation2
end Makoto.S1.Raw.Full.Goal.Ranked.FiniteChain
