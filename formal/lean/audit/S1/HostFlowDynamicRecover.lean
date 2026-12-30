import HostFlowDynamicExecution

/-! Recover host-local execution checks from the allocating package
    contract when the extra allocator declarations are absent. Merely
    checking that allocator declarations are bodyless does not suffice. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic
open Schema Raw Full Raw.Full.Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable [Meaning] {p : Schema.Program} {slots : List Nat} {next : Nat}
    {a : HostReserve.VC.Input} {obs : Machine.Obs} {b : Raw.Budget} {limit : Bool}

/-- Project any verified input to the original host machine. A total
    execution can also be run at a larger statement budget. -/
theorem project (free : HostReserve.Bridge.absent p = true)
    (steps : a.budget.steps ≤ b.steps) (depth : a.budget.depth = b.depth)
    (same : limit = true → a.budget = b)
    (ok : HostReserve.VC.satisfies p a obs limit
      (HostReserve.VC.Bound.visiblePost (HostReserve.VC.Package.promises a.args))) :
    satisfies p a.fid a.args a.input obs a.world b a.fuel limit (promises a.args) := by
  obtain ⟨pos,f,c,s,idx,start,prep,generated⟩ := HostReserve.VC.functionIff.mpr ok
  refine functionIff.mp ⟨by omega,?_⟩
  simp only [Machine.VC.initial,idx,start,prep,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def]
  apply equivalent.mpr
  intro rs
  let z := HostReserve.VC.boot a f s
  let old : Machine.Memory obs := ⟨z.calls,z.world,rs⟩
  have tested := HostReserve.VC.every.mp generated (fun _ => false) rs
  rw [HostReserve.VC.fixed] at tested
  change HostReserve.VC.accept limit
    (HostReserve.VC.Bound.visiblePost (HostReserve.VC.Package.promises a.args) p f)
    (drive machine (HostReserve.engine obs (fun _ => false)) p f a.budget a.fuel c
      (HostReserve.Bridge.add z.next z.stock old)) at tested
  rw [HostReserve.Bridge.exactRun free] at tested
  have eq : old = ⟨Calls.boot f a.fid s b a.input,a.world,rs⟩ := by
    simp only [old,z,HostReserve.VC.boot,Calls.boot,depth]
  rw [← eq]
  have run : Machine.VC.accept limit (promises a.args p f)
      (drive machine (Machine.engine obs) p f a.budget a.fuel c old) := by
    cases result : drive machine (Machine.engine obs) p f a.budget a.fuel c old <;>
      rw [result] at tested <;> exact tested
  rcases StepBudget.compare (cur := machine) (eng := Machine.engine obs) (p := p) (f := f)
      (n := a.fuel) (c := c) (s := old) steps depth with equal | ⟨i,ticks,no⟩
  · rw [← equal]
    exact run
  have allowed := run
  rw [no] at allowed
  rw [same allowed.2] at run
  exact run

theorem recover (free : HostReserve.Bridge.absent p = true)
    (valid : HostReserve.VC.Package.Correct p next) : Execution slots p := by
  intro i _ f code idx body args good pre input
  obtain ⟨safe,finish⟩ := valid i f code idx body args good pre input
  constructor
  · intro obs w b depth n
    exact project (a := ⟨i,args,b,n,next,w,input⟩) free (Nat.le_refl _) rfl
      (fun _ => rfl) ((safe b depth obs w).1 n)
  intro must
  obtain ⟨depth,steps,done⟩ := finish must
  let time := max depth (10*steps+4)
  refine ⟨time,?_⟩
  intro b room high obs w n enough
  unfold time at room high enough
  let small : Raw.Budget := ⟨steps,b.depth⟩
  have result := (done small (by dsimp [small]; omega) (by dsimp [small]; omega)
    (Nat.le_refl _) obs w).2 rfl n (by
      simp only [HostReserve.VC.Bound.threshold,small]
      omega)
  exact project (a := ⟨i,args,small,n,next,w,input⟩) free
    (by dsimp [small]; omega) rfl (by simp) result

theorem recoverIff (checked : selection p slots = true)
    (covers : ∀ i f code, p.fns[i]? = some f → f.body = some code → i ∈ slots)
    (free : HostReserve.Bridge.absent p = true) (next : Nat) :
    Uniform slots p ↔ HostReserve.VC.Package.Correct p next := by
  refine ⟨fun duties => HostReserve.VC.Package.equivalent.mp
    (allocating checked covers ?_ duties next),fun valid => extract (recover free valid)⟩
  unfold HostReserve.Bridge.absent at free
  unfold HostReserve.Bridge.declarations
  rw [List.all_eq_true] at free ⊢
  intro f mem
  have no := free f mem
  split at no <;> first | contradiction | simp_all

#print axioms project
#print axioms recover
#print axioms recoverIff
end Makoto.S1.HostLive.StaticFlow.Dynamic
