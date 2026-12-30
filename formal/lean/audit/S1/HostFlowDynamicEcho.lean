import HostFlowDynamicRecover
import HostMixedReceiptListener

/-! Characterize the actual Echo entries admitted by the host machine.
    Exclude empty argument domains. The ordinary machine's concrete
    rejection at the mutex constructor excludes the listener. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Echo
open Schema Raw Full Raw.Full.Goal Machine.VC
open HostReserve.VC.Package (slot slotIff)
open HostReserve.VC.Package.Echo (Boundary partition NoEntry)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

abbrev slots := HostReserve.VC.Package.Echo.ordinary

variable [Meaning] {p : Schema.Program} {i : Nat}

def InhabitedEntry (p : Schema.Program) (i : Nat) : Prop :=
  ∃ f code args, p.fns[i]? = some f ∧ f.body = some code ∧ source.legal p f args

theorem excluded (none : NoEntry p i) : ¬InhabitedEntry p i := by
  obtain ⟨f,_,idx,_,empty⟩ := none
  rintro ⟨g,_,args,slot,_,legal⟩
  cases Option.some.inj (slot.symm.trans idx)
  exact empty _ legal.1

theorem listener (boundary : Boundary p)
    (decl : HostReserve.Bridge.declarations p = true) : ¬Execution [10] p := by
  intro run
  apply boundary.rejected
  apply slotIff.mp
  intro f code idx body args good pre input
  obtain ⟨safe,finish⟩ := run 10 (by simp) f code idx body args good pre input
  constructor
  · intro b depth obs w
    unfold HostReserve.VC.Package.goals
    apply lifted decl
    exact functionIff.mpr (safe obs w b depth _)
  intro must
  obtain ⟨time,done⟩ := finish must
  refine ⟨time+1,time,?_⟩
  intro b _ room steps obs w
  unfold HostReserve.VC.Package.goals
  apply lifted decl
  apply functionIff.mpr
  apply done b room steps obs w
  simp only [HostReserve.VC.Bound.atFuel,HostReserve.VC.Bound.threshold]
  omega

theorem execute (free : HostReserve.Bridge.absent p = true)
    (boundary : Boundary p) : Execution slots p := by
  intro i inside f code idx body args good pre input
  obtain ⟨safe,finish⟩ :=
    (boundary.executed 0 i inside).2 f code idx body args good pre input
  constructor
  · intro obs w b depth n
    exact project (a := ⟨i,args,b,n,0,w,input⟩) free (Nat.le_refl _) rfl
      (fun _ => rfl) ((safe b depth obs w).1 n)
  intro must
  obtain ⟨depth,steps,done⟩ := finish must
  refine ⟨max depth (10*steps+4),?_⟩
  intro b room high obs w n enough
  let small : Raw.Budget := ⟨steps,b.depth⟩
  have result := (done small (by dsimp [small]; omega) (by dsimp [small]; omega)
    (Nat.le_refl _) obs w).2 rfl n (by
      simp only [HostReserve.VC.Bound.threshold,small]
      omega)
  exact project (a := ⟨i,args,small,n,0,w,input⟩) free
    (by dsimp [small]; omega) rfl (by simp) result

theorem exactSlots (boundary : Boundary p)
    (decl : HostReserve.Bridge.declarations p = true)
    (free : HostReserve.Bridge.absent p = true)
    (examples : HostReserve.VC.Package.Echo.Entrants.check p = true) :
    InhabitedEntry p i ∧ Execution [i] p ↔ i ∈ slots := by
  constructor
  · rintro ⟨entry,run⟩
    obtain ⟨f,code,_,idx,body,_⟩ := id entry
    rcases (partition boundary.table).mp ⟨f,code,idx,body⟩ with ordinary|rfl|rfl|rfl
    · exact ordinary
    · exact (excluded boundary.worker entry).elim
    · exact (listener boundary decl run).elim
    · exact (excluded boundary.closure entry).elim
  intro inside
  obtain ⟨f,code,idx,body,good,pre,_⟩ :=
    HostReserve.VC.Package.Echo.Entrants.concrete boundary examples inside
  refine ⟨⟨f,code,_,idx,body,good,pre⟩,?_⟩
  intro j mem
  cases List.mem_singleton.mp mem
  exact execute free boundary i inside

#print axioms excluded
#print axioms listener
#print axioms execute
#print axioms exactSlots
end Makoto.S1.HostLive.StaticFlow.Dynamic.Echo
