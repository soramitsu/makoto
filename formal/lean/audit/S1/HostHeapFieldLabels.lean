import HostHeapBorrowSafety

/-! A structural step can move a tracked vector into or out of an aggregate.
    Check every child, including children below boxes and variants. -/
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

def structural : Rvalue → Bool
  | .Use _ | .Coerce _ | .Load _ | .Len _ | .Tag _
  | .Array _ | .Struct .. | .Variant .. | .Repeat .. | .Some _ | .None
  | .Unpack _ | .Unbox _ => true
  | _ => false

variable {s t : Store} {v : Full.Value} {os : List Schema.Operand}
    {vs : List Full.Value} {rv : Rvalue} {why : Full.Fault}

theorem reads (names : Valid s) (got : readAll s os = some (vs,t)) :
    vs.all (Full.Value.every label) = true ∧ Valid t := by
  induction os generalizing s vs with
  | nil => cases got; exact ⟨rfl,names⟩
  | cons o os ih =>
    simp only [readAll,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at got
    obtain ⟨⟨x,u⟩,left,⟨xs,r⟩,right,rfl,rfl⟩ := got
    obtain ⟨one,init⟩ := Storage.operand names left
    obtain ⟨more,valid⟩ := ih init right
    exact ⟨by simp [one,more],valid⟩

theorem computed (names : Valid s) (a : structural rv = true)
    (done : compute s rv = .ok (v,t)) : v.every label = true ∧ Valid t := by
  cases rv <;> try contradiction
  all_goals simp only [compute,bindOk,mustOk,pureOk,reqOk,Prod.mk.injEq] at done
  case Use | Coerce => exact Storage.operand names done
  case Load =>
    obtain ⟨_,read,_,_,rfl,rfl⟩ := done
    exact ⟨loadEvery names read,names⟩
  case Len =>
    obtain ⟨_,_,rfl,rfl⟩ := done
    exact ⟨by simp [number,Full.Value.every,label],names⟩
  case Tag =>
    obtain ⟨_,_,_,_,rfl,rfl⟩ := done
    exact ⟨by simp [number,Full.Value.every,label],names⟩
  case Repeat =>
    obtain ⟨⟨x,u⟩,take,_,_,rfl,rfl⟩ := done
    obtain ⟨one,ok⟩ := Storage.operand names take
    refine ⟨?_,ok⟩
    simp only [Full.Value.every,label,Bool.true_and,List.all_eq_true]
    intro y mem
    obtain ⟨_,inside,rfl⟩ := List.mem_map.mp mem
    rw [List.eq_of_mem_replicate inside]
    exact one
  case Some =>
    obtain ⟨⟨x,u⟩,take,rfl,rfl⟩ := done
    obtain ⟨one,ok⟩ := Storage.operand names take
    exact ⟨by simp [Full.Value.every,label,one],ok⟩
  case None =>
    cases done
    exact ⟨by simp [Full.Value.every,label],names⟩
  case Unpack | Unbox =>
    split at done <;> try contradiction
    simp only [bindOk,mustOk] at done
    obtain ⟨_,take,eval⟩ := done
    split at eval <;> try contradiction
    rename_i same
    cases same
    cases eval
    obtain ⟨one,ok⟩ := Storage.operand names take
    simp [Full.Value.every,label] at one
    exact ⟨one,ok⟩
  all_goals
    obtain ⟨⟨xs,u⟩,take,rfl,rfl⟩ := done
    obtain ⟨all,ok⟩ := reads names take
    exact ⟨by simp [Full.Value.every,label,all],ok⟩

theorem failed (a : structural rv = true) (bad : compute s rv = .error why) :
    why = .invalid := by
  by_cases eq : why = .invalid
  · exact eq
  cases rv <;> try contradiction
  all_goals simp only [compute,bindError,mustError,pureError,reqError,eq,and_false,exists_false,false_or] at bad
  all_goals
    split at bad <;> simp only [bindError,mustError,eq,and_false,false_or,Except.error.injEq] at bad
    all_goals try exact bad.symm
    obtain ⟨_,_,bad⟩ := bad
    split at bad <;> simp only [pureError,Except.error.injEq] at bad <;> exact bad.symm

#print axioms computed
#print axioms failed
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Field
