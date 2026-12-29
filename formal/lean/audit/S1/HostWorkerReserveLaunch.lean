import HostWorkerReserveLimits

/-! A successful relay keeps both child states when only worker
    time grows. The parent's checked launch instructions, clock and
    retained data are identical at the same dispatch. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill.Automatic
open Schema Raw.Full Raw.Full.Goal
open WorkerTurn (Config Mem)
open Constructor.Entry.Dispatch.Rules.Levels (workerAt diagnose WorkerStop workerIff)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {n k : Nat}
    {c y : Config} {m u : Mem} {w : Start} {d : Lock}

open Listener
variable {obs : Machine.Obs} {input : HostSpawn.Request} {xs : List Closure.Slot}
    {parent child worker : Node obs} {q v : Start} {clock : Raw.Budget}

theorem eligible (up : Extension b big) (ok : Relay.admissible p input n k xs b = true) :
    Relay.admissible p input n k xs big = true := by
  have le := up.steps
  simp only [Relay.admissible,Bool.and_eq_true,decide_eq_true_eq,up.depth] at ok ⊢
  exact ⟨ok.1,Nat.lt_of_lt_of_le ok.2.1 le,ok.2.2⟩

theorem relay (up : Extension b big)
    (ok : Relay.run p input n k xs b parent = some (child,worker)) :
    Relay.run p input n k xs big parent = some (child,worker) := by
  simp only [Relay.run,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok ⊢
  obtain ⟨_,pass,g,slot,z,entry,returned⟩ := ok
  refine ⟨(),eligible up pass,g,slot,z,entry,?_⟩
  split at returned <;> try contradiction
  rename_i called
  have step : (Raw.step Raw.machine p b {} z).status = .running := by rw [called]
  rw [up.stepped step,called]
  simpa only [Relay.initial,up.depth] using returned

theorem launch (up : Extension b big)
    (ok : Configured.send p clock b q = some (v,w)) :
    Configured.send p clock big q = some (v,w) := by
  simp only [Configured.send,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok ⊢
  obtain ⟨e,ready,u,route,g,paid,src,slots,offer,prepared,x,y,run,eq⟩ := ok
  exact ⟨e,ready,u,route,g,paid,src,slots,offer,prepared,x,y,relay up run,eq⟩

#print axioms eligible
#print axioms relay
#print axioms launch
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill.Automatic
