import HostCellChoicesSetup

/-! Join the deterministic pre-fork path to the decreasing scheduler
    prefix. Quantify over the allocation oracle and all selected tasks
    from the initial pool at the statistics constructor. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Choices
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle}
    {header launch z child : Start} {f : Func} {out : Goal.Out}
    {service : Service} {deny accept finalN finalY : Post.Config}

/-- All choices agree through the first fork or through the earlier
    entry-task exit. A denied allocation does not reach the fork. -/
theorem prelude [Goal.Meaning]
    (input : Accept.inspect p = some (s,header,launch,z,child)) (o : Heap.Oracle)
    (service : Service) :
    if o 0 && o 1 then
      Forced (machine p o service) s.firstPool 7 (.running (incoming s o launch))
    else Forced (machine p o service) s.firstPool (if o 0 then 6 else 3) (.exit (number 2 .U8)) := by
  simp only [Accept.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists,Bool.and_eq_true] at input
  obtain ⟨s,_,_,replay,_,⟨go,_⟩,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩ := input
  have valid := replay
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.some.injEq,Option.pure_def,Prod.mk.injEq,Prod.exists] at replay
  obtain ⟨chain,first,_,hereAtCopy,trace,rfl,rfl,rfl⟩ := replay
  have ready := Mutex.joined first
  split
  · rename_i ok
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨path,live⟩ := grantedSetup (service := service) ready one two
    have arrived := reached valid o one two
    have legacyStep : (legacy p o).dispatch (chain.success o) = .next hereAtCopy := by
      unfold legacy
      exact Accept.Arrived.ordinary arrived trace go _
    have here : (machine p o service).dispatch (chain.success o) = .next hereAtCopy := by
      rw [machine]
      simp only [legacyStep,route]
    exact .step path (fun _ => onlyStep (live.row here))
  · rename_i no
    exact deniedSetup ready (Bool.eq_false_iff.mpr no)

/-- If eleven scheduler actions continue, both wrappers were granted,
    and the chosen worker has already actually fired its service action
    from an intact pre-fork registry. No scheduling policy is assumed. -/
theorem program [Goal.Meaning]
    (input : Accept.inspect p = some (s,header,launch,z,child))
    (check : EchoParent.Launch.inspect p = some (f,out))
    (no : Post.validate p z (Post.selected false) = some (deny,finalN))
    (yes : Post.validate p z (Post.selected true) = some (accept,finalY))
    (path : Nat → Table) (ids : Nat → Nat)
    (initial : path 0 = s.firstPool)
    (moves : ∀ i, i < 11 → Chosen (machine p o service) (path i) (ids i) (.running (path (i+1)))) :
    o 0 = true ∧ o 1 = true ∧ path 7 = incoming s o launch ∧
    ∃ g body sp w i, Goal.EchoStart.Worker p g body sp ∧
      Child.Dispatch p g body z root.budget cells 1 0 child w ∧
      7 ≤ i ∧ i < 11 ∧ ids i = 2 ∧ (path i).cells = (s.finished o).cells ∧
      (path i).tasks.read 2 = some (.live 14 w) ∧
      Tasks.Fire (machine p o service) (path i) 2 14 (service w) (.running (path (i+1))) := by
  let states := fun i => (Tasks.State.running (path i) : State)
  have startEq : states 0 = .running s.firstPool := by rw [← initial]
  have steps (i : Nat) (hi : i < 11) :
      Tasks.Step (machine p o service) (states i) (states (i+1)) := by
    obtain ⟨_,_,read,fire⟩ := moves i hi
    exact .schedule read fire
  have before := prelude input o service
  split at before
  · rename_i ok
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
    have eq : path 7 = incoming s o launch :=
      Tasks.State.running.inj (before.agrees states startEq (fun i hi => steps i (by omega)))
    obtain ⟨_,g,body,sp,w,point,entry,rows⟩ := exhaustive input check one two no yes service
    have hit : Stage (incoming s o launch) z child w deny accept (path (0+7)) 3 := by
      change Stage _ _ _ _ _ _ (path 7) 3
      rw [eq]
      exact .fork
    obtain ⟨j,limit,id,registry,live,fire⟩ := serviceIn rows
      (fun i => path (i+7)) (fun i => ids (i+7)) hit (fun i hi => by
        change Chosen _ (path (i+7)) (ids (i+7)) (.running (path (i+1+7)))
        rw [show i+1+7 = i+7+1 by omega]
        exact moves (i+7) (by omega))
    rw [show j+1+7 = j+7+1 by omega] at fire
    exact ⟨one,two,eq,g,body,sp,w,j+7,point,entry,by omega,by omega,id,registry,live,fire⟩
  · have impossible := before.agrees states startEq (fun i hi => steps i (by split at hi <;> omega))
    contradiction

#print axioms prelude
#print axioms program
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Choices
