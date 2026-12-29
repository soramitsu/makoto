import HostTaskVariableDenial

/-! Extend the configured listener only at a resumed spawn, the
    failure close or the assignment after the counter. Each success
    replays the actual source operation at the renewable budget. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Mutex (Start generic)
open Mutex.Accept
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {q u c : Start} {xs : List Nat} {x : Int} {again : Bool}
    {m : Mutex.Machine} {o : Heap.Oracle}

variable {depth minimum slice : Nat} {act : Mutex.Act} {worker : Raw.Budget}

def restore (p : Schema.Program) (b : Raw.Budget) (q : Start) : Option Mutex.Act :=
  match Again.atPC q with
  | 55 => (resume p b q).map fun r => .next r.2
  | 61 => (denied p b q).map fun d => .atomic 2 3 (EchoCounter.op .failed d.resume)
  | 64 => (countedAt p b q).map .next
  | _ => none

inductive Restored (p : Schema.Program) (b : Raw.Budget) (q : Start) : Mutex.Act → Prop where
  | answer {j v} (h : Returned p b q j v) : Restored p b q (.next v)
  | failure {d} (h : denied p b q = some d) (charge : Cycle.Charge p b q d) :
      Restored p b q (.atomic 2 3 (EchoCounter.op .failed d.resume))
  | loop {v} (h : countedAt p b q = some v) (path : Again.Moved b p [64,0,0,32] q v) :
      Restored p b q (.next v)

theorem restored (hit : restore p b q = some act) : Restored p b q act := by
  unfold restore at hit
  split at hit <;> try contradiction
  · obtain ⟨⟨j,v⟩,read,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact .answer (returned read)
  · obtain ⟨d,read,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact .failure read (charged read).2.2.2.1
  · obtain ⟨v,read,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact .loop read (recorded read).2.2.2.1

def repeatAt (p : Schema.Program) (depth minimum slice : Nat) (base : Mutex.Machine) :
    Mutex.Machine :=
  {base with dispatch := fun q =>
    (restore p (time depth minimum slice q) q).getD (base.dispatch q)}

theorem bypass (other : q.ctrl.live.fid ≠ 10) :
    (repeatAt p depth minimum slice m).dispatch q = m.dispatch q := by
  have no : restore p (time depth minimum slice q) q = none := by
    unfold restore
    split <;> simp [noResume other,(noCharge other).1,(noCharge other).2]
  simp [repeatAt,no]

theorem changed (made : Constructor.make p b q = none) (wrap : Constructor.wrapper p b q = none)
    (hit : restore p (time depth minimum slice q) q = some act) :
    (Constructor.machine p b o (repeatAt p depth minimum slice m)).dispatch q = act ∧
    Restored p (time depth minimum slice q) q act := by
  refine ⟨?_,restored hit⟩
  simp [Constructor.machine,Constructor.driver,Constructor.fallback,made,wrap,repeatAt,hit]

theorem same (no : restore p (time depth minimum slice q) q = none) :
    (Constructor.machine p b o (repeatAt p depth minimum slice m)).dispatch q =
      (Constructor.machine p b o m).dispatch q := by
  simp [Constructor.machine,Constructor.driver,Constructor.fallback,repeatAt,no]


#print axioms restored
#print axioms bypass
#print axioms changed
#print axioms same
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
