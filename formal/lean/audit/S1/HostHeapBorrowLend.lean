import HostHeapStorageSafety

/-! Every argument must inherit its backing names from actual data.
    Taking a loan, including a slice, preserves the old frame too. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Borrow
open Early (Fits Exits Back)
open Unwind (Jump Result Scan merged joined result Allowed)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s t : Store} {q : Schema.Place} {v : Full.Value} {slice : Bool}
    {looks : Calls.Loans} {back : Calls.Targets} {a : Arg} {i : Nat} {mode : ParamMode}

theorem row {w : Row} (ok : Valid s) (found : rowAt s q = some w) :
    w.value.every label = true := by
  simp only [Row.value,Full.Value.every,label,Bool.true_and,List.all_map,List.all_eq_true]
  intro x mem
  exact (rowEvery ok found).2 x (List.mem_of_mem_take (List.mem_of_mem_drop mem))

theorem shared (ok : Valid s) (seen : Full.view s q slice = some v) : v.every label = true := by
  unfold Full.view at seen
  split at seen
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at seen
    obtain ⟨w,found,_,_,rfl⟩ := seen
    exact row ok found
  exact loadEvery ok seen

theorem exclusive (ok : Valid s) (out : Full.take s q slice = some (v,t)) :
    v.every label = true ∧ Valid t := by
  refine ⟨?_,takeEvery ok rfl out⟩
  unfold Full.take at out
  split at out <;> simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at out
  · obtain ⟨w,found,_,_,_,_,_,_,rfl,_⟩ := out
    exact row ok found
  obtain ⟨⟨_,_,_⟩,found,_,_,_,_,_,_,rfl,_⟩ := out
  obtain ⟨slot,seen⟩ := atPlace found
  exact getEvery (List.all_eq_true.mp ok _ (List.mem_of_getElem? slot)) seen

theorem passed (ok : Valid s)
    (got : Calls.pass p slice s i mode a = some (v,looks,back,t)) :
    v.every label = true ∧ Valid t := by
  cases mode <;> cases a <;>
    simp only [Calls.pass,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq,Prod.exists,reduceCtorEq] at got
  all_goals first
    | obtain ⟨_,_,read,rfl,_,_,rfl⟩ := got; exact Storage.operand ok read
    | obtain ⟨_,_,take,rfl,_,_,rfl⟩ := got; exact exclusive ok take
    | obtain ⟨_,seen,rfl,_,_,rfl⟩ := got; exact ⟨shared ok seen,ok⟩
    | obtain ⟨_,_,_,_,rfl,_,_,rfl⟩ := got
      exact ⟨by simp [Constant.value,Full.Value.every,label,List.all_eq_true,number],ok⟩
    | obtain ⟨_,_,rfl,_,_,rfl⟩ := got
      exact ⟨by simp [Calls.scratchBytes,Full.Value.every,label,number],ok⟩

theorem lent {e : Nat → Bool} {qs : List Param} {vs : List Full.Value} {args : List Arg}
    (ok : Valid s) (got : Calls.lend p e s i qs args = some (vs,looks,back,t)) :
    vs.all (Full.Value.every label) = true ∧ Valid t := by
  induction qs generalizing s i args vs looks back with
  | nil => cases args <;> cases got; exact ⟨rfl,ok⟩
  | cons q qs ih =>
    cases args with
    | nil => cases got
    | cons a args =>
      simp only [Calls.lend,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq,Prod.exists] at got
      obtain ⟨_,_,_,_,one,_,_,_,_,rest,rfl,_,_,rfl⟩ := got
      obtain ⟨v,mid⟩ := passed ok one
      obtain ⟨vs,fin⟩ := ih mid rest
      exact ⟨by simp only [List.all_cons,v,vs,Bool.and_self],fin⟩

#print axioms shared
#print axioms exclusive
#print axioms passed
#print axioms lent
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Borrow
