import DataRankedMachine
import DataRankedDigits

/-! Identify a recursive U64 OR and a two-argument shift and XOR
    directly from Core. Arithmetic inside a closed
    expression is evaluated by the original meaning. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.FiniteChain
open Schema
open Digits (arg)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

@[reducible] def empty : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩

def closed (e : Spec) := says (fun _ => false) e

theorem stable {e : Spec} (ok : closed e = true) (M : Meaning) (p : Program) (v : View) :
    @mean M p v e = @mean empty p v e :=
  Same.mean (S := fun _ => false) (by intro _ bad; contradiction) _ _ ok

def call3 (i id : Nat) : Spec → Bool
  | ⟨.Call j [⟨.Local 0,_,_⟩,⟨.Local 1,_,_⟩,⟨.Bound k,_,_⟩],.Int .U64,_⟩ =>
    i == j && id == k
  | _ => false

def frame (i : Nat) : Spec → Option (Nat × Spec)
  | ⟨.If ⟨.Binary .Eq ⟨.Local 2,.MathInt,_⟩ ⟨.Int "0",_,_⟩,.Bool,_⟩ ⟨.Int "0",_,_⟩
      ⟨.Let b ⟨.Binary .Sub ⟨.Local 2,_,_⟩ ⟨.Int "1",_,_⟩,.MathInt,_⟩
        ⟨.Machine .BitOr .U64 [a,t],_,_⟩,_,_⟩,.Int .U64,_⟩ =>
    if call3 i b.id a && closed t then some (b.id,t) else none
  | _ => none

def readFrame (i : Nat) (f : SpecFn) : Option (Nat × Spec) :=
  if f.params = [0,1,2] then frame i f.body else none

def put3 (xs : Args) (i : Int) : Args := [arg xs 0,arg xs 1,.int i]

def prior (f : SpecFn) (id : Nat) (xs : Args) : View :=
  (View.given f xs).bind id (.int ((arg xs 2).num-1))

noncomputable def cursor3 (p : Program) (f : SpecFn) (id : Nat) (t : Spec) : Cursor where
  index := fun xs => arg xs 2
  put := put3
  zero := fun _ => .int 0
  combine := fun xs y =>
    .int (wordMean .BitOr .U64 y.num (@mean empty p (prior f id xs) t).num)
  finite := fun _ => ⟨words 64,fun _ => bitOr _ _⟩
  get := fun _ _ => rfl
  set := fun _ _ _ => rfl

variable {p : Program} {M : Meaning} {i id : Nat} {f : SpecFn} {e t : Spec}

theorem given3 (fp : f.params = [0,1,2]) (xs : Args) :
    (View.given f xs).cur 0 = arg xs 0 ∧ (View.given f xs).cur 1 = arg xs 1 ∧
    (View.given f xs).cur 2 = arg xs 2 := by
  match xs with
  | [] | [_] | [_,_] | _::_::_::_ => simp [View.given,fp,arg,List.lookup_cons]

theorem zero : "0".toInt? = some 0 := Int.toInt?_repr 0
theorem one : "1".toInt? = some 1 := Int.toInt?_repr 1
theorem math : isBool p .MathInt = false := rfl

theorem recur3 (hit : f.params = [0,1,2]) (ok : call3 i id e = true) (xs : Args) :
    @mean M p (prior f id xs) e = @Meaning.value M i (put3 xs ((arg xs 2).num-1)) := by
  unfold call3 at ok
  split at ok <;> try contradiction
  obtain ⟨rfl,rfl⟩ := show _ ∧ _ from Bool.and_eq_true_iff.mp ok |>.imp eq_of_beq eq_of_beq
  have word : isBool p (.Int .U64) = false := rfl
  obtain ⟨a,b,_⟩ := given3 hit xs
  simp only [mean,means,prior,word,Bool.false_eq_true,if_false,View.bind,if_true,a,b,put3]

theorem equation3 (ok : readFrame i f = some (id,t)) (xs : Args) :
    @mean M p (.given f xs) f.body = (cursor3 p f id t).body (@Meaning.value M i) xs := by
  unfold readFrame at ok
  split at ok <;> try contradiction
  rename_i fp
  generalize f.body = raw at ok ⊢
  unfold frame at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i valid
  cases ok
  obtain ⟨call,tail⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨_,_,index⟩ := given3 fp xs
  have self := recur3 (p := p) (M := M) fp call xs
  unfold prior at self
  simp only [numeric,intOp,mean,meanBinary,math,zero,one,index,Image.numInt,Option.getD_some,
    Bool.false_eq_true,if_false,judgedYes,self,stable tail M p]
  simp only [either,Cursor.body,cursor3]
  split <;> rfl

#print axioms stable
#print axioms recur3
#print axioms equation3
end Makoto.S1.Raw.Full.Goal.Ranked.FiniteChain
