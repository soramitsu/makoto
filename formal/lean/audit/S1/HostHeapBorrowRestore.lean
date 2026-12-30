import HostHeapBorrowLend

/-! The caller receives each exclusive value in order, followed by
    the function's own return value. Restored elements and newly
    allocated buffers retain the backing-name invariant. -/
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

def Values (outs : List (Option Schema.Place × Full.Value)) :=
  ∀ z ∈ outs, z.2.every label = true

variable {s t : Store} {q : Schema.Place} {v : Full.Value} {up : Calls.Act} {back : Calls.Targets}
    {outs : List (Option Schema.Place × Full.Value)} {views : List Nat} {dst : Option Nat}

theorem collected (ok : Valid s) (got : Calls.collect views back s = some (outs,t)) :
    Values outs := by
  induction back generalizing s outs with
  | nil => cases got; simp [Values]
  | cons pair back ih =>
    obtain ⟨i,opt⟩ := pair
    simp only [Calls.collect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq,Prod.exists] at got
    obtain ⟨_,_,_,_,take,_,_,rest,rfl,rfl⟩ := got
    obtain ⟨v,mid⟩ := exclusive ok take
    exact List.forall_mem_cons.mpr ⟨v,ih mid rest⟩

theorem given (ok : Valid s) (names : v.every label = true)
    (got : give s q v = some t) : Valid t := by
  unfold give at got
  split at got
  · exact assignEvery ok names got
  rename_i w found
  split at got <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at got
  obtain ⟨_,⟨eq,_⟩,_,fill,stored⟩ := got
  refine fillEvery ok found eq ?_ fill stored
  simpa [Full.Value.every,label] using names

theorem restored (ok : Valid s) (names : Values outs)
    (got : Calls.restore views outs s = some t) : Valid t := by
  induction outs generalizing s with
  | nil => cases got; exact ok
  | cons pair outs ih =>
    obtain ⟨first,more⟩ := List.forall_mem_cons.mp names
    obtain ⟨_|q,v⟩ := pair
    · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp got
      exact ih ok more rest
    simp only [Calls.restore,Option.bind_eq_bind,Option.bind_eq_some_iff] at got
    obtain ⟨_,_,_,put,rest⟩ := got
    exact ih (given ok first put) more rest

theorem resumed (ok : Valid up.store) (names : Values outs) (out : v.every label = true)
    (got : Calls.resume up dst outs v = some t) : Valid t := by
  obtain ⟨s,restore,last⟩ := Option.bind_eq_some_iff.mp got
  have live := restored ok names restore
  cases dst
  · simp only [Calls.result,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at last
    obtain ⟨_,_,rfl⟩ := last
    exact live
  obtain ⟨_,_,put⟩ := Option.bind_eq_some_iff.mp last
  exact assignEvery live out put

#print axioms collected
#print axioms given
#print axioms restored
#print axioms resumed
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Borrow
