import HostWorkerJointClock

/-! List all successful steps of the joint scheduler. Park time
    and repeated grant alternatives do not change the reached state.
    This enumeration alone does not rule out failed operations. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Listener
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster freshPool)
open Mutex.Accept.Continuous.Duration (ListenerRules)
variable {m : Mutex.Machine} {s t u : Joint} {w : Start} {d : Raw.Budget}
    {k : Choice} {ks : List Choice} {xs : List Nat}
    {minimum slice : Nat} {a : HostBox.Request HostReserve.VC.Package.Echo.Parent.emptyObs}

def controls (m : Mutex.Machine) (s : Joint) (i : Nat) : List Choice :=
  match s.pool.tasks.read i with
  | some (.live _ w) =>
    .signal i :: (Segments.grants (m.dispatch w)).map (Choice.select i)
  | _ => []

def candidates (m : Mutex.Machine) (s : Joint) : List Choice :=
  .park 0 :: .wake :: (List.range s.pool.tasks.next).flatMap (controls m s)

def moves (p : Schema.Program) (b d : Raw.Budget) (m : Mutex.Machine) (s : Joint) :=
  (candidates m s).filterMap (step p b d m s)

theorem options (rows : Roster s.pool) {tag : Nat}
    (live : s.pool.tasks.read i = some (.live tag w)) :
    ∀ k ∈ controls m s i, k ∈ candidates m s := by
  intro k mem
  exact .tail _ (.tail _ (List.mem_flatMap.mpr
    ⟨i,List.mem_range.mpr (rows.active live).2.1,mem⟩))

theorem enumerated (origin : Origins p b m) (rows : Roster s.pool)
    (ok : step p b d m s k = some t) : t ∈ moves p b d m s := by
  apply List.mem_filterMap.mpr
  cases k with
  | park now => exact ⟨.park 0,.head _,by simpa only [step,timeless p d s now] using ok⟩
  | wake => exact ⟨.wake,.tail _ (.head _),ok⟩
  | signal i =>
    obtain ⟨q,_,_,_,live,_⟩ := (signalled ok).issued
    exact ⟨.signal i,options rows live _ (by simp [controls,live]),ok⟩
  | select i yes =>
    obtain ⟨_,tag,w,live,_⟩ := ordinary origin ok
    obtain ⟨g,admit,hit⟩ := granted live ok
    exact ⟨.select i g,options rows live _ (by simp [controls,live,admit]),hit⟩

theorem picked (origin : Origins p b m) (hit : t ∈ moves p b d m s) :
    ∃ k, step p b d m s k = some t ∧ Event p b d m s k t := by
  obtain ⟨k,_,ok⟩ := List.mem_filterMap.mp hit
  exact ⟨k,ok,taken origin ok⟩


#print axioms options
#print axioms enumerated
#print axioms picked
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree
