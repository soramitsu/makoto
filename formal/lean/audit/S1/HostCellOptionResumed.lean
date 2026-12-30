import HostCellOptionDispatch

/-! The caller returns to site 55 after either fork outcome. Route
    its decoded option through the four-tick conversion and detach
    path at the caller's own clock. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.OptionStep
open Schema Raw.Full Mutex.Accept Listener.Configured
open Constructor.Entry.Dispatch.Rules.Levels
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {v u : Mutex.Start} {p : Schema.Program} {level minimum slice : Nat}
    {worker b : Raw.Budget} {base : Mutex.Machine} {o : Heap.Oracle} {j : Post.Task}

theorem copiedSite (copy : sharedCopy v = true) :
    place Raw.machine v.ctrl.live.stack = 50 := by
  unfold sharedCopy at copy
  split at copy <;> try contradiction
  rename_i w rest stack
  simp only [place,stack]
  cases fetch : Raw.machine.fetch w with
  | none => simp [fetch] at copy
  | some pair =>
    obtain ⟨stmt,next⟩ := pair
    rw [fetch] at copy
    simp only [Option.any_some,EchoShared.instruction] at copy
    split at copy <;> try contradiction
    all_goals simp_all [Option.bind_eq_some_iff]

theorem resumed (site : place Raw.machine v.ctrl.live.stack = 55)
    (hit : Listener.Configured.resume p (time level minimum slice v) v = some (j,u)) :
    let d := route p level minimum slice worker base .resuming
    (Constructor.machine p b o d).dispatch v = .next u ∧
      Returned p (time level minimum slice v) v j u := by
  intro d
  have ran := returned hit
  have clear : sharedCopy v = false := by
    cases copy : sharedCopy v with
    | false => rfl
    | true => have := copiedSite copy; omega
  refine ⟨?_,ran⟩
  rw [Listener.transparent ran.clear]
  unfold d
  rw [route,aside (by omega) (by omega) clear]
  simp [returning,finishAt,repeatAt,restore,shutdown,Again.atPC,site,hit]

#print axioms copiedSite
#print axioms resumed
end Makoto.S1.HostLive.StaticFlow.CellStep.OptionStep
