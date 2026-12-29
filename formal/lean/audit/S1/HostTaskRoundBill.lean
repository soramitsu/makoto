import HostTaskRoundCharges
import HostTaskRoundCounterStart

/-! A zero constructor on the decoded entry fixes the counter
    on all running suffixes. For replayed parent rounds and worker
    turns we can also separate the two sources of increments. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Tasks.Selection (fork readCell readCell_iff)
open Cycle (Stamp)
variable {m : Mutex.Machine} {r t u : Mutex.Table} {yes charge : Bool}
    {q w : Mutex.Start} {s : Stamp} {misses : Nat}

variable {a : HostBox.Request emptyObs} {es xs ys : List Event}

theorem counterFromBytes (ok : release bs a [] = some (p,r)) (zero : zeroSetup p a = true)
    (path : Tasks.Reachable (fullDriver p a) (.running r) (.running t)) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧
    (∃ q f c st, Opening p a q f c st ∧
      Reach p f a (tailDriver p a) (origin a f c st) (.jobs (.running t))) ∧
    (∃ log, Log (fullDriver p a) r log t) ∧
    ∀ log, Log (fullDriver p a) r log t → Counter t (tally log) := by
  obtain ⟨repr,run,_⟩ := complete ok
  obtain ⟨q,g,c,s,_,opening,setup,trace⟩ := run.entry
  refine ⟨repr,⟨q,g,c,s,opening,opening.runs
    (Growth.append (Growth.append setup trace.endpoints.2.2.1) path)⟩,logExists path,?_⟩
  intro log logged
  simpa only [Nat.zero_add] using logged.counter (initialCounter ok zero)

theorem mixedCounter (hit : interleave bs a es = some (p,t)) (zero : zeroSetup p a = true) :
    Inventory t (account [] es) ∧ ∃ r k, release bs a [] = some (p,r) ∧
      Charges (fullDriver p a) r [] es t k ∧ k ≤ turns es ∧
      Counter t (denials es + k) ∧ ∀ log, Log (fullDriver p a) r log t →
        residue (tally log) = residue (denials es + k) := by
  obtain ⟨r,first,steps,_⟩ := interleaved hit
  obtain ⟨k,bill⟩ := charged steps
  have last : Counter t (denials es + k) := by
    simpa only [Nat.zero_add] using bill.value (initialCounter first zero)
  refine ⟨(fromBytes hit).2.1,r,k,first,bill,bill.bound,last,?_⟩
  intro log logged
  have endCell := last.value
  rw [((counterFromBytes first zero bill.trace.run).2.2.2 log logged).value] at endCell
  exact congrArg Tasks.Cell.value (Option.some.inj endCell)

theorem prefixCounter (hit : interleave bs a (xs ++ ys) = some (p,t))
    (zero : zeroSetup p a = true) :
    ∃ mid k, interleave bs a xs = some (p,mid) ∧ Inventory mid (account [] xs) ∧
      k ≤ turns xs ∧ Counter mid (denials xs + k) ∧
      Tasks.Reachable (fullDriver p a) (.running mid) (.running t) := by
  obtain ⟨mid,front,inv,back,_⟩ := interleave_cut hit
  obtain ⟨_,_,k,_,_,bound,cell,_⟩ := mixedCounter front zero
  exact ⟨mid,k,front,inv,bound,cell,back.run⟩


#print axioms counterFromBytes
#print axioms mixedCounter
#print axioms prefixCounter
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
