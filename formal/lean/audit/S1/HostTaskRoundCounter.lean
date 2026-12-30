import HostTaskRoundCounterFire

/-! A granted parent round leaves the word unchanged. A denial
    charges it exactly once between the conversion and the loop back.
    Worker charges are separate scheduled selections. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Cycle (Stamp)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Mutex.Machine} {r t u : Mutex.Table}
    {i j tag : Nat} {q w : Mutex.Start} {s : Stamp}
    {a : HostBox.Request emptyObs} {ds : Schedule}

variable {n misses : Nat} {yes charge : Bool}
open Tasks.Selection (readCell_iff fork)

theorem localCounter (hit : localStep (fullDriver p a) r charge = some t)
    (start : Counter r n) : Counter t (n + (if charge then 1 else 0)) := by
  unfold localStep at hit
  split at hit <;> try contradiction
  rename_i q live
  split at hit <;> try contradiction
  · rename_i w _ action
    cases hit
    exact ⟨start.fresh,start.value⟩
  · rename_i op _ action
    obtain ⟨old,read,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    have shape := dispatchCounter (p := p) (a := a) (q := q)
    rw [action] at shape
    exact counterFire (m := fullDriver p a) (i := 1) (tag := 10) shape rfl
      (.atomic (readCell_iff.mp read)) start

theorem settleCounter (hit : settle (fullDriver p a) r yes = some t)
    (start : Counter r n) : Counter t (n + (if yes then 0 else 1)) := by
  cases yes
  · simp only [settle,Bool.false_eq_true,if_false,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨_,step,_,mid,done⟩ := hit
    exact localCounter done (localCounter mid (localCounter step start))
  · simp only [settle,if_true,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨_,step,_,mid,done⟩ := hit
    cases mid
    exact localCounter done (localCounter step start)

theorem roundCounter (hit : round (fullDriver p a) r s yes misses = some t)
    (start : Counter r n) : Counter t (n + (if yes then 0 else 1)) := by
  unfold round at hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨_,done,_,_,rfl⟩ := hit
  apply settleCounter done
  cases yes <;> exact ⟨start.fresh,start.value⟩

theorem parentCounter (hit : play (fullDriver p a) r s ds = some t)
    (start : Counter r n) : Counter t (n + (ds.length - grants ds)) := by
  induction ds generalizing n r s with
  | nil =>
    simp only [play] at hit
    split at hit <;> try contradiction
    cases hit
    exact start
  | cons head ds ih =>
    obtain ⟨grant,misses⟩ := head
    obtain ⟨z,first,rest⟩ := Option.bind_eq_some_iff.mp hit
    have counted := ih rest (roundCounter first start)
    have bound : grants ds ≤ ds.length := List.length_filter_le _ _
    have same : n + (((grant,misses) :: ds).length - grants ((grant,misses) :: ds)) =
        (n + (if grant then 0 else 1)) + (ds.length - grants ds) := by
      cases grant <;> simp [grants,List.filter] at bound ⊢ <;> omega
    rw [same]
    exact counted

#print axioms localCounter
#print axioms settleCounter
#print axioms roundCounter
#print axioms parentCounter

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
