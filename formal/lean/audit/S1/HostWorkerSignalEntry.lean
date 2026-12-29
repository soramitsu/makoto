import HostWorkerSignalTrace

/-! Check a joint trace from the decoded Echo entry. The initial
    parent has no pending permit. The terminal rule requires an
    active main thread and both source releases before returning zero. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {w : Start} {c z : Config} {m : Mem}

open Listener
variable {base : Mutex.Machine} {i tag minimum slice : Nat} {yes : Bool}
    {a : HostBox.Request emptyObs} {act : Mutex.Act} {budget : Raw.Budget}

variable {s t : Joint} {now : Nat}

open Constructor.Entry.Dispatch.Rules.Levels.Rounds (freshPool)
variable {bs : List UInt8} {ks : List Choice}

def fresh (w : Start) : Joint := ⟨freshPool w,{id := 1}⟩

def check (bs : List UInt8) (a : HostBox.Request emptyObs) (minimum slice : Nat)
    (b budget : Raw.Budget) (ks : List Choice) :
    Option (Schema.Program × Start × Joint) := do
  let (p,w,r) ← Configured.replay bs a minimum slice b []
  let t ← play p b budget (Configured.activeAt p a minimum slice b) ⟨r,{id := 1}⟩ ks
  return (p,w,t)

theorem start {r : Table} (hit : Configured.replay bs a minimum slice b [] = some (p,w,r)) :
    r = freshPool w := by
  simp only [Configured.replay,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨v,_,_,_,hit⟩ := hit
  split at hit <;> try contradiction
  simp only [Option.bind_eq_some_iff,Configured.turns,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at hit
  obtain ⟨_,rfl,rfl,rfl,rfl⟩ := hit
  rfl

theorem fromCore (ok : check bs a minimum slice b budget ks = some (p,w,t)) :
    Raw.decodeAll bs = some p ∧ a.fid = 10 ∧
    Constructor.Entry.Dispatch.start p a = .handoff w ∧
    Trace p b budget (Configured.activeAt p a minimum slice b) (fresh w) ks t := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,r,init,_,run,rfl,rfl,rfl⟩ := ok
  obtain ⟨dec,fid,handoff,_⟩ := Configured.replayed init
  rw [start init] at run
  exact ⟨dec,fid,handoff,played boundOrigin run⟩

def zero (p : Schema.Program) (budget : Raw.Budget) (base : Mutex.Machine) (t : Joint) :=
  match t.pool.tasks.read 1 with
  | some (.live 10 u) =>
    decide (t.main.wait = Cooperative.Wait.ready) && t.main.wake.isNone && t.main.result.isNone &&
      Configured.returnedZero p budget base u
  | _ => false

theorem returns (ok : zero p budget base t = true) :
    Cooperative.Active t.main ∧
    (∃ u c frame, t.pool.tasks.read 1 = some (.live 10 u) ∧ Positive.Ended p budget u c frame) ∧
    Tasks.Step base (.running t.pool) (.exit (number 0 .U8)) := by
  unfold zero at ok
  split at ok <;> try contradiction
  rename_i u live
  simp only [Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨ready,no⟩,active⟩,ok⟩ := ok
  unfold Configured.returnedZero at ok
  split at ok <;> try contradiction
  rename_i x y complete ret
  obtain ⟨⟨c,frame,last⟩,_⟩ := Positive.finished complete
  refine ⟨⟨ready,no,active⟩,⟨u,c,frame,live,last⟩,.schedule live ?_⟩
  rw [ret,← beq_iff_eq.mp ok]
  exact (Positive.terminal complete _ _ _).mpr rfl

theorem issuedExit (ok : check bs a minimum slice b budget ks = some (p,w,t))
    (result : zero p budget (Configured.activeAt p a minimum slice b) t = true) :
    let base := Configured.activeAt p a minimum slice b
    Raw.decodeAll bs = some p ∧ Constructor.Entry.Dispatch.start p a = .handoff w ∧
    Trace p b budget base (fresh w) ks t ∧ Cooperative.Active t.main ∧
    Tasks.Step base (.running t.pool) (.exit (number 0 .U8)) :=
  ⟨(fromCore ok).1,(fromCore ok).2.2.1,(fromCore ok).2.2.2,
    (returns result).1,(returns result).2.2⟩


#print axioms start
#print axioms fromCore
#print axioms returns
#print axioms issuedExit
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
