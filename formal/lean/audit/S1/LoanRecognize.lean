import LoanRecognizeShape

/-! Infer a shape, check the signatures, graph, call plans, contracts,
layout and complete decoded code. No fragment, fuel, temporary count
or evidence of a service correspondence is supplied by the caller. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize
open Control Steps
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

structure Shape where
  term : Fragment
  count : Nat

def Shape.fuel (a : Shape) := depth a.term + 8

def extract (p : Schema.Program) : Option Shape := do
  let l ← layout p 9
  let f ← p.fns[9]?
  let [_,_,_,⟨.While _ _ _ _ body _,_,_⟩,_,_] := (← f.body) | none
  return ⟨guess (body.drop 4),l.slots.length - 7⟩

deriving instance DecidableEq for Schema.Param

def signature (p : Schema.Program) (i : Nat) (flags : List Bool) : Bool :=
  match p.fns[i]? with
  | none => false
  | some fn => !fn.isPublic && !fn.test && fn.contractCases.isEmpty &&
      decide (fn.params = [⟨0,.Value⟩,⟨1,.RefMut⟩] ∧ fn.locals.map (·.isMutable) = flags)

def stepLayout : Layout :=
  ⟨[.Int .U8,.Array (.Struct 1) 2,.Int .U8],.Int .U8⟩

def signatures (p : Schema.Program) (n : Nat) :=
  signature p 9 ([false,false,true,true,false,false,false] ++ List.replicate n false) &&
  signature p 10 [false,false,false] && decide (layout p 10 = some stepLayout)

def recognize (p : Schema.Program) : Option Shape :=
  match extract p with
  | none => none
  | some a =>
    if connected p && signatures p a.count && Infer.accepts p a.term a.fuel a.count
    then some a else none

variable {p : Schema.Program} {a : Shape}

theorem recognize_iff (p : Schema.Program) (a : Shape) :
    recognize p = some a ↔ extract p = some a ∧ Interface p ∧ signatures p a.count = true ∧
      Infer.accepts p a.term a.fuel a.count = true := by
  cases h : extract p with
  | none => simp [recognize,h]
  | some b =>
    simp only [recognize,h,Option.some.injEq,Bool.and_eq_true,connected_iff]
    split
    · rename_i good
      simp only [Bool.and_eq_true,connected_iff] at good
      constructor
      · intro h
        cases Option.some.inj h
        exact ⟨rfl,good.1.1,good.1.2,good.2⟩
      · exact fun h => congrArg some h.1
    · rename_i bad
      simp only [Bool.and_eq_true,connected_iff] at bad
      constructor
      · intro h
        contradiction
      · rintro ⟨rfl,link,sig,test⟩
        exact (bad ⟨⟨link,sig⟩,test⟩).elim

def Verified (p : Schema.Program) (a : Shape) : Prop :=
  extract p = some a ∧ Interface p ∧ signatures p a.count = true ∧
  Infer.Accepted p a.term a.fuel a.count ∧
  ∀ n : Nat, n ≤ 255 → ∀ r : Steps.Input, Frames.Complete p 9 a.fuel a.term a.count
    (argument n r.value) (Infer.Outcome p n r)

theorem sound (accepted : recognize p = some a) : Verified p a := by
  obtain ⟨found,link,sig,test⟩ := (recognize_iff p a).mp accepted
  exact ⟨found,link,sig,Infer.exact_test.mp test,fun _ fit r =>
    Infer.all_schedules link test fit r⟩

#print axioms recognize_iff
#print axioms sound
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize
