import HostWorkerReserveSearch

/-! If the ceiling is adequate the finite search succeeds. Retain
    the original failing schedule as well as the larger run and
    bind both to one decoded caller, program, entry and tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill.Automatic
open Schema Raw.Full Raw.Full.Goal
open WorkerTurn (Config Mem)
open Constructor.Entry.Dispatch.Rules.Levels (workerAt diagnose WorkerStop workerIff)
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
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Log freshPool)
open Duration (ListenerRules Single)
variable {v : Table} {ys : Duration.Events}
variable {cap fee : Nat}

structure Reserved (bs : List UInt8) (a : HostBox.Request emptyObs)
    (minimum slice : Nat) (b : Raw.Budget) (ds : List (Nat × Bool)) (cap : Nat)
    (p : Schema.Program) (q : Start) (big : Raw.Budget) (t : Table) : Prop where
  decoded : Raw.decodeAll bs = some p
  entry : Constructor.Entry.Dispatch.start p a = .handoff q
  original : Tasks.Reachable (activeAt p a minimum slice b) (Tasks.initial 10 q) (.fault .invalid)
  raised : Extension b big
  charged : ∃ r fee, Configured.replay bs a minimum slice b ds = some (p,q,r) ∧
    survey p b (activeAt p a minimum slice b) r = some fee ∧
    b.steps < fee ∧ fee ≤ big.steps ∧ big.steps ≤ cap
  renewed : Configured.replay bs a minimum slice big ds = some (p,q,t)
  checks : let model := activeAt p a minimum slice big
    ∀ v ∈ tables p big model (room big t) t,
      Segments.progress p big model v = true ∧ serviced p big model v = true

theorem reserved (ok : reserve bs a minimum slice b ds cap = some (p,q,big,t)) :
    Reserved bs a minimum slice b ds cap p q big t := by
  simp only [reserve,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨z,w,r,start,fee,ask,found⟩ := ok
  obtain ⟨size,seen,trialRun⟩ := List.exists_of_findSome?_eq_some found
  simp only [trial,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,List.all_eq_true] at trialRun
  obtain ⟨_,_,_,again,_,checks,rfl,rfl,rfl,rfl⟩ := trialRun
  obtain ⟨dec,_,entry,_⟩ := Configured.replayed start
  obtain ⟨issued,_,launch,_⟩ := Configured.replayed again
  cases Option.some.inj (dec.symm.trans issued)
  cases entry.symm.trans launch
  obtain ⟨strict,u,mem,i,problem⟩ := observed ask
  obtain ⟨lo,hi⟩ := limits seen
  have reach := (Segments.afterReplay start mem).1
  exact ⟨dec,entry,.step reach problem.failed.2,⟨Nat.le_trans (Nat.le_of_lt strict) lo,rfl⟩,
    ⟨r,fee,start,ask,strict,lo,hi⟩,again,checks⟩

theorem sufficient (hit : Configured.replay bs a minimum slice b ds = some (p,q,r))
    (need : survey p b (activeAt p a minimum slice b) r = some fee)
    (fits : fee ≤ cap) (passes : (trial bs a minimum slice b ds cap).isSome = true) :
    (reserve bs a minimum slice b ds cap).isSome = true := by
  simp only [reserve,hit,need,Option.bind_eq_bind,Option.bind_some,List.isSome_findSome?]
  exact List.any_eq_true.mpr ⟨cap,last fits,passes⟩

#print axioms reserved
#print axioms sufficient
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill.Automatic
