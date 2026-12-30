import HostWorkerRefillReplay

/-! A successful retry witnesses the same decoded program and
    entry on both sides. The original fault remains reachable in
    the short driver. The larger driver checks every worker prefix. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill
open Schema Raw.Full Raw.Full.Goal
open WorkerTurn (Config Mem)
open Constructor.Entry.Dispatch.Rules.Levels (Contains)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {n k : Nat}
    {c y : Config} {m u : Mem} {w : Start} {d : Lock}

open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener
open Listener.Configured (activeAt)
open Listener.Segments (room tables)
variable {bs : List UInt8} {a : HostBox.Request emptyObs} {ds : List (Nat × Bool)}
    {minimum slice extra : Nat} {base : Mutex.Machine} {r t : Table} {q : Start}

structure Retried (bs : List UInt8) (a : HostBox.Request emptyObs)
    (minimum slice : Nat) (b : Raw.Budget) (ds : List (Nat × Bool)) (extra : Nat)
    (p : Schema.Program) (q : Start) (big : Raw.Budget) (t : Table) : Prop where
  decoded : Raw.decodeAll bs = some p
  entry : Constructor.Entry.Dispatch.start p a = .handoff q
  original : Tasks.Reachable (activeAt p a minimum slice b) (Tasks.initial 10 q) (.fault .invalid)
  enlarged : Extension b big
  reserved : ∃ r k, Configured.replay bs a minimum slice b ds = some (p,q,r) ∧
    estimate p b (activeAt p a minimum slice b) r = some k ∧ big.steps = k + extra
  renewed : Configured.replay bs a minimum slice big ds = some (p,q,t)
  checks : let model := activeAt p a minimum slice big
    ∀ v ∈ tables p big model (room big t) t,
      Segments.progress p big model v = true ∧ serviced p big model v = true

theorem retried (ok : retry bs a minimum slice b ds extra = some (p,q,big,t)) :
    Retried bs a minimum slice b ds extra p q big t := by
  simp only [retry,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨z,w,r,start,k,quote,_,_,_,again,_,checks,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨dec,_,entry,_⟩ := Configured.replayed start
  obtain ⟨issued,_,launch,_⟩ := Configured.replayed again
  cases Option.some.inj (dec.symm.trans issued)
  cases entry.symm.trans launch
  obtain ⟨strict,fault,_⟩ := estimated start quote
  exact ⟨dec,entry,fault,⟨Nat.le_trans (Nat.le_of_lt strict) (Nat.le_add_right _ _),rfl⟩,
    ⟨r,k,start,quote,rfl⟩,again,checks⟩

#print axioms retried
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill
