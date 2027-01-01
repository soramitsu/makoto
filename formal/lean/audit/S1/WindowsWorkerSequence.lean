import WindowsWorkerExecuted
import WindowsWorkerPair

/-! Match one successful fork with four Windows list changes. Allow
    earlier thread-creation failures to have consumed Windows IDs.
    No caller-supplied mapping of the two task names is needed. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {code : Codes Raw.Full.Value}
    {x : System Raw.Window Raw.Full.Value} {cfg last : Raw.Config Raw.Window}
    {xs : List (Network.Answer Raw.Full.Value)} {out : Calls.Good}
open Lifecycle.Windows

variable {past : List (Lifecycle.Windows.Change Raw.Full.Value)}
    {s : Links.State Raw.Full.Value} {q : Raw.Config Raw.Window}
    {before : List (Network.Answer Raw.Full.Value)} {a : Network.Answer Raw.Full.Value}
    {fid : Nat}

def Collected (past : List (Lifecycle.Windows.Change Raw.Full.Value))
    (k j : Nat) (v : Raw.Full.Value) :=
  let reserve := (past ++ [.spawn j]) ++ [.update k (.reserve j) .keep]
  let publish := reserve ++ [.update k (.finish v) .keep]
  let take := publish ++ [.update k (.collect j) (.copy j v)]
  1 < k ∧ k ≠ j ∧ ∃ u t z,
    Links.Trace Links.start reserve u ∧ Links.find k u.rows = held j none ∧
    Links.Step u (.update k (.finish v) .keep) t ∧ Links.find k t.rows = held j (some v) ∧
    Links.Step t (.update k (.collect j) (.copy j v)) z ∧
    Links.Trace Links.start take z ∧ Links.Valid z ∧ Links.find k z.rows = none ∧
    ∀ tail w, Links.Trace z tail w → Links.find k w.rows = none ∧ tail.flatMap (actions k) = []

theorem collected (path : Route p b code x cfg last xs fid)
    (cut : Executed p b code x xs out before a q)
    (prior : Links.Trace Links.start past s)
    (count : x.pool.next = (Numbering.decode past).next) (room : s.last + 1 < 2^64) :
    let z := run Raw.machine p b code x before
    let names := Numbering.decode past
    names.key z.pool.current.id = s.last + 1 ∧
    Collected past (names.key z.pool.current.id) (names.key (sleeper x.pool).status.id) a.value := by
  have alone := path.1.solo
  obtain ⟨_,_,_,worker,_,_,_,_,_,_⟩ := cut
  have space : (liveOthers x.pool).length + 1 < 4096 := by simp [liveOthers,alone]
  obtain ⟨_,_,same,_,key,u,trace,row⟩ :=
    Numbering.paired (request := true) prior count path.1.fresh (by simp [alone]) room ⟨rfl,space⟩
  rw [same] at row key
  dsimp only
  rw [worker]
  refine ⟨key,?_⟩
  let m := Numbering.decode past
  have child : 1 < m.key x.pool.next := by
    rw [key]
    exact Nat.lt_succ_of_le (Links.reachable prior).1.1
  obtain ⟨t,finish,valid,ready⟩ := Links.publish (Links.reachable trace).1 child row a.value
  obtain ⟨z,take,ok,gone,later⟩ := Links.collect valid child ready
  exact ⟨child,Nat.ne_of_gt ((Numbering.aligned prior).order _ _ path.1.fresh),u,t,z,
    trace,row,finish,ready,take,Numbering.appendStep (Numbering.appendStep trace finish) take,
    ok,gone,later⟩

#print axioms collected
end Makoto.S1.Cooperative.Network.Typed.Fork
