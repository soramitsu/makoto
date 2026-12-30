import HostTaskNested

/-! The level table comes from the decoded package. Successful
    review alone is a graph and permission result. The existing
    mixed safety goals and a clock argument for residual actions
    are still required for every execution to terminate. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {xs : List Stmt} {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}

def inspected (bs : List UInt8) : Option Schema.Program := do
  let p ← EchoLock.decode bs
  guard (review p = .accepted)
  return p

theorem inspectedSound (ok : inspected bs = some p) :
    Raw.decodeAll bs = some p ∧ review p = .accepted := by
  simp only [inspected,EchoLock.decodeExact,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,dec,_,checked,rfl⟩ := ok
  exact ⟨dec,checked⟩

theorem permissionFromBytes (ok : inspected bs = some p) :
    (∀ y, Raw.Represents bs y ↔ y = p) ∧
    (∀ i, ¬ Chain p i i) ∧
    ∀ i j, Chain p i j → level p j < level p i ∧ ∃ f g,
      p.fns[i]? = some f ∧ p.fns[j]? = some g ∧ ∀ e ∈ g.effects, e ∈ f.effects := by
  obtain ⟨dec,reviewed⟩ := inspectedSound ok
  exact ⟨Raw.uniqueAt dec,fun _ path => cycle path reviewed,fun _ _ path => path.checked reviewed⟩

open HostReserve.VC (actual)
variable [Meaning] {input : HostReserve.VC.Input} {inv : Contract obs} {rest : Driver obs} {tags : WorkerTags}

theorem totalFromBytes (ok : inspected bs = some p)
    (checked : Goals p input f false inv rest tags)
    (steps : Clocked p input.budget inv rest) :
    (∀ y, Raw.Represents bs y ↔ y = p) ∧
    ∀ o, ∀ rs : Machine.Tape obs,
      let req := actual input o rs
      Complete p req f rest (rates p input.budget) (read bs req) := by
  obtain ⟨dec,reviewed⟩ := inspectedSound ok
  exact total dec checked (remaining (strict reviewed) steps)

def checkStrata (bs : List UInt8) : Option Schema.Program := do
  let p ← EchoLock.decode bs
  guard (stratified p)
  return p

omit [Meaning] in
theorem strataSound (ok : checkStrata bs = some p) :
    Raw.decodeAll bs = some p ∧ declarations p = true ∧ permissions p = true ∧
    Suitable p (tier p) := by
  simp only [checkStrata,EchoLock.decodeExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,dec,_,tested,rfl⟩ := ok
  exact ⟨dec,accepted tested⟩

theorem recursiveFromBytes (ok : checkStrata bs = some p)
    (checked : Goals p input f false inv rest tags)
    (steps : Clocked p input.budget inv rest) :
    (∀ y, Raw.Represents bs y ↔ y = p) ∧
    ∀ o, ∀ rs : Machine.Tape obs,
      let req := actual input o rs
      Complete p req f rest (charge (tier p) input.budget) (read bs req) := by
  obtain ⟨dec,_,_,safe⟩ := strataSound ok
  exact total dec checked (remaining safe steps)

#print axioms strataSound
#print axioms recursiveFromBytes
#print axioms inspectedSound
#print axioms permissionFromBytes
#print axioms totalFromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
