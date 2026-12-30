import HostFlowDynamicDeclared
import HostFlowDynamicSelection
import HostSubsetReserve

/-! A closed selection admits a row-by-row converse. The allocation
    table can be checked at any one initial cursor. The result applies
    to every cursor, without requirements on the unselected rows. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared
open Schema Raw Full Raw.Full.Goal Machine.VC
open HostReserve.VC.Package (slot slotIff)
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable [Meaning] {p : Schema.Program} {slots : List Nat} {bs : List UInt8}
    {i next : Nat} {full : Bool}

/-- Lift an individual host execution to the allocating rule at any
    cursor. This direction does not need the selection invariant. -/
theorem liftRow (decl : HostReserve.Bridge.declarations p = true)
    (run : Execution [i] p) (next : Nat) :
    slot HostReserve.VC.Bound.verified p next i := by
  apply slotIff.mp
  intro f code idx body args good pre input
  obtain ⟨safe,finish⟩ := run i (by simp) f code idx body args good pre input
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

/-- Recover all fuels from one verified allocation row, including the
    common termination threshold over worlds and reply streams. -/
theorem rowIff (checked : selection p slots = true)
    (decl : HostReserve.Bridge.declarations p = true) (inside : i ∈ slots) (next : Nat) :
    Execution [i] p ↔ slot HostReserve.VC.Bound.verified p next i := by
  refine ⟨fun run => liftRow decl run next,?_⟩
  intro proven j mem
  cases List.mem_singleton.mp mem
  intro f code idx body args good pre input
  obtain ⟨safe,finish⟩ := proven f code idx body args good pre input
  constructor
  · intro obs w b depth n
    exact project (a := ⟨i,args,b,n,next,w,input⟩) checked decl inside
      (Nat.le_refl _) rfl (fun _ => rfl) ((safe b depth obs w).1 n)
  intro must
  obtain ⟨depth,steps,done⟩ := finish must
  refine ⟨max depth (10*steps+4),?_⟩
  intro b room high obs w n enough
  let small : Raw.Budget := ⟨steps,b.depth⟩
  have result := (done small (by dsimp [small]; omega) (by dsimp [small]; omega)
    (Nat.le_refl _) obs w).2 rfl n (by
      simp only [HostReserve.VC.Bound.threshold,small]
      omega)
  exact project (a := ⟨i,args,small,n,next,w,input⟩) checked decl inside
    (by dsimp [small]; omega) rfl (by simp) result

theorem rowsIff (checked : selection p slots = true)
    (decl : HostReserve.Bridge.declarations p = true) (next : Nat) :
    Uniform slots p ↔ ∀ i ∈ slots, slot HostReserve.VC.Bound.verified p next i := by
  rw [executionIff checked]
  constructor
  · intro run j mem
    apply (rowIff checked decl mem next).mp
    intro k inside
    cases List.mem_singleton.mp inside
    exact run j mem
  intro verified j mem
  exact (rowIff checked decl mem next).mpr (verified j mem) j (by simp)

theorem recoverIff (checked : selection p slots = true)
    (covers : ∀ i f code, p.fns[i]? = some f → f.body = some code → i ∈ slots)
    (decl : HostReserve.Bridge.declarations p = true) (next : Nat) :
    Uniform slots p ↔ HostReserve.VC.Package.Correct p next := by
  exact ⟨fun duties => HostReserve.VC.Package.equivalent.mp
    (allocating checked covers decl duties next),
    fun valid => (rowsIff checked decl next).mpr fun j _ => valid j⟩

theorem fromBytes (ok : inspect bs full = some (p,slots)) :
    (∀ q, Represents bs q ↔ q = p) ∧
    ∀ next, Uniform slots p ↔ ∀ i ∈ slots, slot HostReserve.VC.Bound.verified p next i := by
  obtain ⟨read,_,checked,decl,_⟩ := inspected ok
  exact ⟨uniqueAt read,rowsIff checked decl⟩

/-- On a full selection only one allocator cursor is needed to supply
    the generated conditions and the task contract for all drivers. -/
theorem allCursors (ok : inspect bs true = some (p,slots))
    (valid : HostReserve.VC.Package.Correct p next) :
    Uniform slots p ∧ ∀ cursor, HostReserve.VC.Package.AllGoals p cursor ∧
      HostReserve.VC.Package.Correct p cursor ∧ ∀ drivers,
        Coverage.AllGoals p cursor drivers ∧ Coverage.Correct bs p cursor drivers := by
  obtain ⟨read,_,checked,decl,covers⟩ := inspected ok
  have duties := (recoverIff checked (covers rfl) decl next).mpr valid
  exact ⟨duties,(program read checked (covers rfl) decl duties).2.2⟩

#print axioms liftRow
#print axioms rowIff
#print axioms rowsIff
#print axioms recoverIff
#print axioms fromBytes
#print axioms allCursors
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared
