import HostMixedShutdownSenderNetwork

/-! A sender receipt is an actual successful standalone call.
    Erasing its windows retains both the memory and the tape. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.SendLoop
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g f : Func} {x y z : Tag}
    {s t : Store} {m u : Mem} {a : Advice} {b : Budget}
    {k : StmtKind} {i j n len : Nat} {sp : Span} {d e : Full.Change}
    {h r : Watch} {c v : Config Block} {xs ys body : Raw.Block}
    {tail : Spine Block} {l : Loop}
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Continuous.Duration.SharedEntry.Walk.Rounds (Charged)
variable {msg : HostLive.Machine.Change emptyObs}

open Continuous.Duration.SharedEntry.Walk
open HostLive.StaticFlow.Worker (IOState)

theorem firstStack {cfg : Config Window} (ok : valid p = true)
    (start : beginAt machine p 5 = some cfg) : InSender (erase machine cfg) := by
  simp only [valid,Option.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨_,fn,slot,code,bodyAt,checked⟩ := ok
  simp only [beginAt,slot,bodyAt,Option.bind_eq_bind,Option.pure_def,Option.bind_some,Option.some.injEq] at start
  subst cfg
  simp only [InSender,erase,eraseStart]
  exact ⟨rfl,_,.next (flow checked) .done⟩

theorem charges {h : Calls.State} {fd : Int} {xs : List Int} {k acc sent : Nat}
    {io last : IOState emptyObs} {record : Raw.Full.Value}
    (net : network p = true) (ok : valid p = true)
    (receipt : Send.Receipt p f h fd xs n k acc s io last sent record)
    (charged : Charged io) : Charged last := by
  obtain ⟨base,high,cfg,t,out,start,_,ran,_,eq,_⟩ := receipt.history
  subst last
  have first := firstStack ok start
  have moved := congrArg (project (cur := machine)) ran
  rw [simulates] at moved
  have lastStep := networkDrive net (Bool.and_eq_true_iff.mp ok).1 first (by exact charged) moved
  exact lastStep

#print axioms firstStack
#print axioms charges
end Makoto.S1.Raw.EchoBudget.Guards.SendLoop
