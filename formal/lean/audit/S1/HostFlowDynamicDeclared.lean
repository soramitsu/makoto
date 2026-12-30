import HostFlowDynamicExecution

/-! Reverse the allocation bridge on a checked host selection. The two
    allocating operations may be declared without bodies. A call to
    either one would be invalid on the host machine, which is excluded
    by the stack invariant before any postcondition is used. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared
open Schema Raw Full Raw.Full.Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {slots : List Nat} {f : Func} {b : Raw.Budget}
    {obs : Machine.Obs} {root : Origin} {c : Raw.Config Window} {m : Calls.State}
    {a : HostReserve.VC.Input} {limit : Bool}

/-- Agreement on the whole history, including named faults and limits,
    from any state satisfying the checked invariant. -/
theorem exactRun (checked : selection p slots = true)
    (decl : HostReserve.Bridge.declarations p = true)
    (inv : Inv slots.contains root p b c m)
    (w : Effects.World) (rs : Machine.Tape obs) (n next : Nat)
    (stock : List Nat) (o : HostBox.Oracle) :
    drive machine (HostReserve.engine obs o) p f b n c
      (HostReserve.Bridge.add next stock ⟨m,w,rs⟩) =
    HostReserve.Bridge.liftResult next stock
      (drive machine (Machine.engine obs) p f b n c ⟨m,w,rs⟩) := by
  apply Or.resolve_right (HostReserve.Bridge.compareRuns True fun _ ks =>
    HostReserve.Bridge.admissibleEffect decl ks)
  rintro ⟨_,site,ticks,bad⟩
  exact (neverInvalid (advances (closedCalls checked)) inv w rs bad).1 rfl

/-- Reflect a verified entry at the same budget, or a total entry at
    any larger step allowance. The entry itself supplies the invariant. -/
theorem project [Meaning] (checked : selection p slots = true)
    (decl : HostReserve.Bridge.declarations p = true) (inside : a.fid ∈ slots)
    (steps : a.budget.steps ≤ b.steps) (depth : a.budget.depth = b.depth)
    (same : limit = true → a.budget = b)
    (ok : HostReserve.VC.satisfies p a obs limit
      (HostReserve.VC.Bound.visiblePost (HostReserve.VC.Package.promises a.args))) :
    satisfies p a.fid a.args a.input obs a.world b a.fuel limit (promises a.args) := by
  obtain ⟨pos,g,k,s,idx,start,prep,generated⟩ := HostReserve.VC.functionIff.mpr ok
  have begins : Calls.Begins p a.fid a.args a.budget g k s :=
    ⟨pos,idx,start,by rw [← Raw.initial machine,start]; rfl,prep⟩
  have valid := closedCalls checked _ (List.contains_iff_mem.mpr inside) _ idx
  have inv := entered valid begins a.input
  refine functionIff.mp ⟨by omega,?_⟩
  simp only [Machine.VC.initial,idx,start,prep,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def]
  apply equivalent.mpr
  intro rs
  let z := HostReserve.VC.boot a g s
  let old : Machine.Memory obs := ⟨Calls.boot g a.fid s a.budget a.input,a.world,rs⟩
  have tested := HostReserve.VC.every.mp generated (fun _ => false) rs
  rw [HostReserve.VC.fixed] at tested
  have eq := exactRun (f := g) checked decl inv a.world rs a.fuel z.next z.stock (fun _ => false)
  change HostReserve.VC.accept limit
    (HostReserve.VC.Bound.visiblePost (HostReserve.VC.Package.promises a.args) p g)
    (drive machine (HostReserve.engine obs (fun _ => false)) p g a.budget a.fuel k
      (HostReserve.Bridge.add z.next z.stock old)) at tested
  erw [eq] at tested
  have run : Machine.VC.accept limit (promises a.args p g)
      (drive machine (Machine.engine obs) p g a.budget a.fuel k old) := by
    change HostReserve.VC.accept limit _
      (HostReserve.Bridge.liftResult z.next z.stock
        (drive machine (Machine.engine obs) p g a.budget a.fuel k old)) at tested
    cases result : drive machine (Machine.engine obs) p g a.budget a.fuel k old <;>
      rw [result] at tested <;> exact tested
  have boot : old = ⟨Calls.boot g a.fid s b a.input,a.world,rs⟩ := by
    simp only [old,Calls.boot,depth]
  rw [← boot]
  rcases StepBudget.compare (cur := machine) (eng := Machine.engine obs) (p := p) (f := g)
      (n := a.fuel) (c := k) (s := old) steps depth with equal | ⟨i,ticks,no⟩
  · rw [← equal]
    exact run
  have allowed := run
  rw [no] at allowed
  rw [same allowed.2] at run
  exact run

#print axioms exactRun
#print axioms project
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared
