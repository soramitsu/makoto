import HostTypedMixedDirect

/-! Universal quantification over continuation drivers rules out a constructor
    transfer. A driver that faults at its first request witnesses this. The
    constructor and wrapper may intercept several operations before the driver
    is consulted. Each consumes one of the finite remaining control ticks. -/
namespace Makoto.S1.Cooperative.Network.Typed.Mixed
open Schema Raw.Full Raw.Full.Goal HostLive
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC (actual)

set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {R : Property}
    {obs : Machine.Obs} {f : Func} {a : HostBox.Request obs} {allow : Bool}
    {b : Raw.Budget} {o : HostBox.Oracle} {q : Node obs} {z : PoolState obs}
    {r : StaticFlow.CellStep.Pool obs} {i t : Nat}

def refusal (obs : Machine.Obs) : Driver obs := ⟨fun _ => .fault .invalid,fun _ v _ => v⟩

private theorem reachesFault (n : Nat) (le : b.steps - q.ctrl.ticks ≤ n)
    (path : Tasks.Reachable (Constructor.machine p b o (refusal obs)) z (.running r))
    (live : r.tasks.read i = some (.live t q)) :
    Tasks.Reachable (Constructor.machine p b o (refusal obs)) z (.fault .invalid) := by
  induction n using Nat.strongRecOn generalizing q r with
  | ind n ih =>
    cases made : make p b q with
    | some d =>
      obtain ⟨_,_,call,_⟩ := (prepared made).source
      let u := registered p b q d r.cells.next
      let s := update p b q d r i t
      have move : Tasks.Step (Constructor.machine p b o (refusal obs)) (.running r)
          (.running s) := by
        apply Tasks.Step.schedule live
        simp only [Constructor.machine,driver,made]
        exact .newCell
      have nextLive : s.tasks.read i = some (.live t u) := by
        simp [s,u,update,Tasks.Pool.resume,Tasks.Table.put]
      have tick : u.ctrl.ticks = q.ctrl.ticks + 1 := call.tick
      exact ih (b.steps-u.ctrl.ticks) (by have := call.room; omega) (Nat.le_refl _)
        (.step path move) nextLive
    | none =>
      cases packed : wrapper p b q with
      | some x =>
        obtain ⟨_,_,_,_,call,_⟩ := (verified packed).call
        let u := result p b q x o
        have move : Tasks.Step (Constructor.machine p b o (refusal obs)) (.running r)
            (.running (r.resume i t u)) := by
          apply Tasks.Step.schedule live
          simp only [Constructor.machine,driver,made,fallback,packed]
          exact .next
        have nextLive : (r.resume i t u).tasks.read i = some (.live t u) := by
          simp [Tasks.Pool.resume,Tasks.Table.put]
        have tick : u.ctrl.ticks = q.ctrl.ticks + 1 := call.tick
        exact ih (b.steps-u.ctrl.ticks) (by have := call.room; omega) (Nat.le_refl _)
          (.step path move) nextLive
      | none =>
        refine .step path (Tasks.Step.schedule live ?_)
        simp only [Constructor.machine,driver,made,fallback,packed,refusal]
        exact .fault

theorem noTransfer [Meaning] (handoff : Transferred bs p a f (refusal obs) allow) : False := by
  obtain ⟨q,_,_,_,safety,_⟩ := handoff
  obtain ⟨c,t,h,_,_,all⟩ := safety
  let start : StaticFlow.CellStep.Pool obs :=
    ⟨Tasks.Table.empty.push (.live a.fid q),Tasks.Table.empty⟩
  have live : start.tasks.read 1 = some (.live a.fid q) := rfl
  have fault : Tasks.Reachable (Constructor.machine p a.budget a.oracle (refusal obs))
      (Tasks.initial a.fid q) (.fault .invalid) :=
    reachesFault _ (Nat.le_refl _) .refl live
  exact (all _ (h.runs fault)).2.1 .invalid rfl

theorem ordinaryCase [Meaning] (ok : Decision R bs p a f (refusal obs) allow) :
    Completed R bs p a f ∨ (allow = true ∧ Refused bs p a) := by
  rcases ok with done|transfer|short
  · exact .inl done
  · exact False.elim (noTransfer transfer)
  · exact .inr short

theorem universal (all : ∀ drivers, Certified R bs p drivers) : Ordinary R bs p := by
  have one := all (fun obs _ => refusal obs)
  refine ⟨one.1.1,one.1.2.1,?_⟩
  intro m eqs next i f code idx body args good pre input
  letI : Meaning := m
  obtain ⟨safe,total⟩ := one.2 m eqs next i f code idx body args good pre input
  refine ⟨fun b obs w n o rs => ordinaryCase (safe b obs w n o rs),?_⟩
  intro must
  obtain ⟨d,s,done⟩ := total must
  exact ⟨d,s,fun b deep long obs w n room o rs =>
    ordinaryCase (done b deep long obs w n room o rs)⟩

#print axioms noTransfer
#print axioms ordinaryCase
#print axioms universal
end Makoto.S1.Cooperative.Network.Typed.Mixed
