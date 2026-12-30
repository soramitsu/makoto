import HostFlowDynamicSource

/-! Feed the same local checks to the allocating and task tables.
    Bodyless allocator declarations are allowed. This route uses no
    allocation operation or scheduler step, so every oracle and every
    scheduler driver agrees on the result. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic
open Schema Raw Full Raw.Full.Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable [Meaning] {p : Schema.Program} {slots : List Nat} {bs : List UInt8}
    {a : HostReserve.VC.Input} {obs : Machine.Obs} {limit : Bool}

theorem lifted (decl : HostReserve.Bridge.declarations p = true)
    (ok : conditions p a.fid a.args a.input obs a.world a.budget a.fuel limit
      (promises a.args)) :
    HostReserve.VC.conditions p a obs limit
      (HostReserve.VC.Bound.visiblePost (HostReserve.VC.Package.promises a.args)) := by
  have step := HostReserve.Bridge.extendEntry (a := a) decl ok
  apply HostReserve.VC.functionIff.mpr
  apply HostReserve.VC.Package.weaken _ (HostReserve.VC.functionIff.mp step)
  rintro g c z v ⟨_,_,valid,_⟩
  exact valid

theorem allocating (ok : selection p slots = true)
    (covers : ∀ i f code, p.fns[i]? = some f → f.body = some code → i ∈ slots)
    (decl : HostReserve.Bridge.declarations p = true)
    (duties : Uniform slots p) (next : Nat) : HostReserve.VC.Package.AllGoals p next := by
  intro i f code idx body args good pre input
  have inside := covers i f code idx body
  obtain ⟨safe,finish⟩ := duties i inside f code idx body args good pre input
  constructor
  · intro b depth obs w
    unfold HostReserve.VC.Package.goals
    apply lifted decl
    exact StaticFlow.condition ok inside idx body good depth (safe obs w b depth) (by simp)
  intro finite
  obtain ⟨time,proof⟩ := finish finite
  refine ⟨time+1,time,?_⟩
  intro b depth room steps obs w
  unfold HostReserve.VC.Package.goals
  apply lifted decl
  apply condition ok inside idx body good (proof b room steps obs w) room steps
  simp only [HostReserve.VC.Bound.atFuel,HostReserve.VC.Bound.threshold]
  omega

open CellStep.Constructor.Entry.Dispatch.Rules.Levels

theorem program (read : decodeAll bs = some p) (ok : selection p slots = true)
    (covers : ∀ i f code, p.fns[i]? = some f → f.body = some code → i ∈ slots)
    (decl : HostReserve.Bridge.declarations p = true)
    (duties : Uniform slots p) :
    (∀ q, Represents bs q ↔ q = p) ∧ whole satisfies p source ∧
    ∀ next, HostReserve.VC.Package.AllGoals p next ∧ HostReserve.VC.Package.Correct p next ∧
      ∀ drivers, Coverage.AllGoals p next drivers ∧ Coverage.Correct bs p next drivers := by
  refine ⟨uniqueAt read,(sourceIff read ok covers).2.mp (localGoals duties),?_⟩
  intro next
  have goals := allocating ok covers decl duties next
  refine ⟨goals,HostReserve.VC.Package.equivalent.mp goals,?_⟩
  intro drivers
  have tasks := Coverage.liftTable (drivers := drivers) goals
  exact ⟨tasks,Coverage.table read tasks⟩

#print axioms lifted
#print axioms allocating
#print axioms program
end Makoto.S1.HostLive.StaticFlow.Dynamic
