import HostCellFiniteMeetingPoll

/-! The release consumes a resumed thread and a completed worker.
    For every prefix of any enabled schedule, it succeeds precisely
    when no meeting step remains, with the same answer and registry. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Meeting
open Schema Raw.Full SharedCells HostReserve.VC.Package.Echo.Parent
open Retire (Cleared Resident Released Erased aligned afterCounter afterMutex residual)
open Owners (baseTable)
open Mutex.Lifetime.Retire (Cells erase)
open Ending (Ctrl)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {f : Func} {s : Chain} {z child g : Start}
    {a u v q w : Start} {r t : Table} {name : Nat → Nat} {b : Raw.Budget} {last : Ctrl}

open Raw.Full.Goal hiding present
open Joint (present)
open Park (codes)
open Park.Recheck (limit)

variable {now : Nat} {cancel timeout : Int} {m m' : Cooperative.Meta Raw.Full.Value}
    {phase : Phase} {outs : Cooperative.Codes Raw.Full.Value}

open Joined (Path)
open Park.Recheck (polledAgain)

def release (p : Schema.Program) (f : Func) (name : Nat → Nat) (x : Snapshot) :
    Option (Joint.Live × Ctrl × Raw.Full.Value) := do
  let .resumed := x.phase | none
  let some (.done 14 _) := x.pool.tasks.read 2 | none
  let pool ← poll p f x
  Joint.execute p limit f name pool

theorem quiescent {x : Snapshot} {out : Joint.Live × Ctrl × Raw.Full.Value}
    (ok : release p f name x = some out) : ∀ y, ¬ Step p f b now outs x y := by
  unfold release at ok
  split at ok <;> try contradiction
  rename_i ready
  split at ok <;> try contradiction
  rename_i _ done
  rintro y ⟨i,ran⟩
  cases i with
  | worker =>
    simp only [turn,worker,done] at ran
    contradiction
  | parent =>
    simp only [turn,caller] at ran
    split at ran <;> simp [ready] at ran

theorem exactResult (ok : Park.Recheck.check bs = some (p,f,s,z,child,g,u,v,q,last))
    (job : Park.Worker p f s g w r)
    (complete : Joint.Finished p limit f name (present (polledAgain p r v) q) q last) :
    let next := present (polledAgain p r v) q
    release p f name (result p limit r u) = some (Joint.vacant limit p name next q,last,number 0 .U8) := by
  intro next
  have done : (result p limit r u).pool.tasks.read 2 = some (.done 14 Raw.Full.unit) := rfl
  have ready : (result p limit r u).phase = .resumed := rfl
  simp only [release,ready,done,selected ok job,Option.bind_eq_bind,Option.bind_some,complete.executed,next]

theorem everyPrefix (ok : Park.Recheck.check bs = some (p,f,s,z,child,g,u,v,q,last))
    (ne : name 1 ≠ name 2) :
    (∀ y, Raw.Represents bs y ↔ y = p) ∧ Park.Recheck.Completed p f s z child g u v q last ∧
    ∃ w r, Park.Worker p f s g w r ∧
      Tasks.Step (full p f) (.running (present r u)) (.running (present (Park.finished r) u)) ∧
      Joint.Finished p limit f name (present (polledAgain p r v) q) q last ∧
      ∀ now cancel timeout,
      let move := Step p f limit now (codes cancel timeout)
      let begin := start r u
      let goal := result p limit r u
      let next := present (polledAgain p r v) q
      Path move begin 2 goal ∧ Path move begin 3 goal ∧
      ∀ k x, Path move begin k x →
        k ≤ 3 ∧ (∃ n, n+k ≤ 3 ∧ Path move x n goal) ∧
        ((∀ y, ¬move x y) ↔ x = goal) ∧
        (∀ out, release p f name x = some out ↔ x = goal ∧
          out = (Joint.vacant limit p name next q,last,number 0 .U8)) := by
  obtain ⟨unique,done,w,r,job,_,_,wake,_,_,complete⟩ := Joint.retried ok ne
  refine ⟨unique,done,w,r,job,(post (u := u) (phase := .atCall) job (wake 0 0 0).before).2,complete,?_⟩
  intro now cancel timeout move begin goal next
  obtain ⟨all,short,long⟩ := converges job done.parkSite (wake now cancel timeout)
  refine ⟨short,long,?_⟩
  intro k x path
  obtain ⟨len,rest⟩ := Joined.residual all path
  obtain ⟨⟨n,tail⟩,stop⟩ := Joined.terminal rest
  have room := (Joined.residual rest tail).1
  refine ⟨len,⟨n,by omega,tail⟩,stop,?_⟩
  intro out
  have success := exactResult ok job complete
  constructor
  · intro got
    have eq : x = goal := stop.mp (quiescent got)
    rw [eq] at got
    exact ⟨eq,Option.some.inj (got.symm.trans success)⟩
  · rintro ⟨eq,rfl⟩
    rw [eq]
    exact success

#print axioms quiescent
#print axioms exactResult
#print axioms everyPrefix

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Meeting
