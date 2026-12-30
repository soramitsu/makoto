import HostMixedSoloContinued

/-! A replay of task ids and spawn decisions for the combined driver.
    Atomic loads read the registry at selection. Neither host replies
    nor mutex executions are supplied by this schedule. -/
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

open Mutex.Accept.Continuous.Duration
open Rounds (Log freshPool)
variable {r t u : Mutex.Table} {ds : List (Nat × Bool)} {ys : Events}
    {yes : Bool} {act : Mutex.Act}

def turns (m : Mutex.Machine) : List (Nat × Bool) → Mutex.Table → Option Mutex.Table
  | [],r => some r
  | (j,ok)::ds,r => do
    let t ← Tasks.Selection.select m r j {grant := ok}
    turns m ds t

theorem firing (hit : Tasks.Selection.next m r i j {grant := yes} act = some t) :
    Tasks.Fire m r i j act (.running t) := by
  apply Tasks.Selection.fires _ hit
  cases act <;> first | trivial | contradiction | simp [Tasks.Selection.next] at hit

theorem selection (hit : Tasks.Selection.select m r i {grant := yes} = some t) :
    ∃ tag q, r.tasks.read i = some (.live tag q) ∧
      Tasks.Fire m r i tag (m.dispatch q) (.running t) := by
  unfold Tasks.Selection.select at hit
  split at hit <;> try contradiction
  rename_i tag w live
  exact ⟨tag,w,live,firing hit⟩

theorem logged (prior : Log m r ys t) (hit : turns m ds t = some u) :
    ∃ es, Log m r (ys ++ es) u ∧ es.map Prod.fst = ds.map Prod.fst := by
  induction ds generalizing t ys with
  | nil =>
    simp only [turns,Option.some.injEq] at hit
    subst u
    exact ⟨[],by simpa using prior,rfl⟩
  | cons move rest ih =>
    obtain ⟨idx,allowed⟩ := move
    rw [turns] at hit
    obtain ⟨_,run,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨tag,w,live,fire⟩ := selection run
    obtain ⟨es,path,same⟩ := ih (.record prior live fire) more
    exact ⟨(idx,m.dispatch w)::es,by simpa [List.append_assoc] using path,by simp [same]⟩

theorem measured (law : ListenerRules p b m) (hit : turns m ds (freshPool q) = some t) :
    ∃ es, Log m (freshPool q) es t ∧ es.map Prod.fst = ds.map Prod.fst ∧
      ds.length ≤ (ds.map Prod.fst).count 1 * (b.steps+1) := by
  obtain ⟨es,path,same⟩ := logged .start hit
  have log : Log m (freshPool q) es t := path
  have cost := law.turns (Single.start q) log
  have len := congrArg List.length same
  simp only [List.length_map] at len
  simp only [Mutex.Accept.Continuous.Duration.count,same,len] at cost
  exact ⟨es,log,same,cost⟩


#print axioms firing
#print axioms selection
#print axioms logged
#print axioms measured
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
