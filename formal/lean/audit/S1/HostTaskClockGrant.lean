import HostTaskClockRun

/-! A granted branch can be replayed against a shorter allowance
    reaching its endpoint, even when the intervening pop is free. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

variable {b budget : Raw.Budget} {u : Mutex.Start} {k : Tasks.Kind}
    {c ctrl : Raw.Config Raw.Window} {op : EchoShared.Op} {adv : Raw.Advice}

theorem paidEvent (ok : (Raw.step Raw.machine p b adv c).status = .running)
    (depth : budget.depth = b.depth)
    (fit : (Raw.step Raw.machine p b adv c).state.ticks ≤ budget.steps) :
    spent Raw.machine budget c = false ∧
      Raw.step Raw.machine p budget adv c = Raw.step Raw.machine p b adv c := by
  have earlier := Nat.le_trans (Sequence.later _) fit
  have free := (metered earlier (show (Raw.step Raw.machine p b adv c).status ≠ .switched
    by rw [ok];decide)).mpr fit
  exact ⟨free,samePaid (unspent (.inl ok)) free depth adv⟩

theorem paidAdvance (ok : advance p b q op adv = some ctrl) (depth : budget.depth = b.depth)
    (fit : ctrl.ticks ≤ budget.steps) :
    advance p budget q op adv = some ctrl := by
  obtain ⟨_,_,_,before,go,rfl⟩ := stepped ok
  obtain ⟨after,same⟩ := paidEvent go depth fit
  simpa only [advance,before,after,same] using ok

theorem paidGrant (ok : unwrapPath p b q k true = some ctrl) (depth : budget.depth = b.depth)
    (fit : ctrl.ticks ≤ budget.steps) : unwrapPath p budget q k true = some ctrl := by
  simp only [unwrapPath,ite_true,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,beq_iff_eq] at ok ⊢
  obtain ⟨head,started,_,first,_,pop,last⟩ := ok
  have lo := Nat.le_trans (Sequence.later _) ((stepped last).2.2.2.2.2 ▸ fit :
    (Raw.step Raw.machine p b {} (Raw.step Raw.machine p b {}
      (Raw.step Raw.machine p b {} head).state).state).state.ticks ≤ budget.steps)
  have popPaid := (paidEvent pop depth lo).2
  have mid := Nat.le_trans (Sequence.later _) lo
  have firstPaid := (paidEvent first depth mid).2
  have high := Nat.le_trans (Sequence.later _) mid
  refine ⟨head,paidAdvance started depth high,(),?_,(),?_,?_⟩
  · rw [firstPaid];exact first
  · rw [firstPaid,popPaid];exact pop
  rw [firstPaid,popPaid]
  exact paidAdvance last depth fit

theorem paidOption (ok : unwrap p b q k = some (u,none)) (depth : budget.depth = b.depth)
    (fit : u.ctrl.ticks ≤ budget.steps) : unwrap p budget q k = some (u,none) := by
  simp only [unwrap,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def] at ok ⊢
  obtain ⟨i,ready,v,s,read,ok⟩ := ok
  refine ⟨i,ready,v,s,read,?_⟩
  split at ok
  case isFalse =>
    cases k <;> simp [Option.bind_eq_some_iff] at ok
  rename_i granted
  rw [if_pos granted]
  simp only [Option.bind_eq_some_iff] at ok ⊢
  obtain ⟨j,clear,t,boundAt,value,has,l,localOk,c,path,out,moved,endFrame,done,eq⟩ := ok
  cases eq
  exact ⟨j,clear,t,boundAt,value,has,l,localOk,c,paidGrant path depth fit,out,moved,endFrame,done,rfl⟩

#print axioms paidEvent
#print axioms paidAdvance
#print axioms paidGrant
#print axioms paidOption
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
