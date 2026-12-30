import HostHeapFieldLocal

/-! Accept an actual BoundsCheck only when its literal operand is in
    the statically known interval. Construct the runtime ticket as usual.
    A missing array extent or a dynamic operand leaves this check open. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Field
open Early (Fits Exits Back)
open Unwind (Jump Result Scan merged joined result Allowed)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def fixed (p : Schema.Program) (f : Func) (st : Static.St) (c : ConstVal) (q : Schema.Place) :=
  (Static.operand p f st (.Const c)).any fun z =>
    (Static.spot p f z.2 q).any fun t =>
      (Static.row p t).any fun r => r.2.any fun size =>
        match Full.constant c with
        | some (.node (.number i .Usize) []) => decide (0 ≤ i ∧ i < (size : Int))
        | _ => false

variable {s : Store} {p : Schema.Program} {f : Func} {st u : Static.St}
    {dst : Nat} {c : ConstVal} {q : Schema.Place}

theorem indexOk (names : Valid s) (m : Static.Models p f st s)
    (ok : Static.atomic p f st (.BoundsCheck dst (.Const c) q) = some u)
    (legal : fixed p f st c q = true) :
    ∃ d, Full.perform f s (.BoundsCheck dst (.Const c) q) = .ok d ∧ Valid d.data := by
  simp only [Static.atomic,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists] at ok
  obtain ⟨t,b,first,a,types,e,n,shape,_,⟨temp,rfl,safe,_,_⟩,_,bound,rfl⟩ := ok
  obtain ⟨v,r,read,good,modeled⟩ := Static.operandOk m first
  obtain ⟨i,rfl,range⟩ := Static.isNumber good
  have val : Full.constant c = some (number i .Usize) := by
    simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at read
    obtain ⟨_,hit,rfl,_⟩ := read
    exact hit
  obtain ⟨_,w,win⟩ := Static.windowed modeled types shape
    (Static.readyReaches safe) fun _ _ _ _ at' go => Static.readyFull modeled safe at' go
  have inside : 0 ≤ i ∧ i < (w.hi-w.lo : Nat) := by
    cases n with
    | none => simp [fixed,first,types,shape] at legal
    | some len =>
      rw [win.size len rfl]
      simpa [fixed,first,types,shape,val,number] using legal
  obtain ⟨t',_,stored,_,_⟩ := Static.entered' modeled bound (.number range)
  refine ⟨{data := {t' with tickets := records q w [(dst,i.toNat)] ++ t'.tickets}},?_,?_⟩
  · simp only [Full.perform,temp,read,win.found,stored,number,require,must,ite_true,bind,Except.bind]
    simp [inside.1,inside.2,pure,Except.pure]
  · have unchanged : s = r := by
      simp [readOperand,val] at read
      exact read
    subst r
    have one : (number i .Usize).every label = true := by simp [Full.Value.every,label,number]
    exact assignEvery (t := t') names one stored

#print axioms indexOk
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Field
