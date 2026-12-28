import HostTaskMutexOwners
import EchoRecordSchedule

/-! The lock payload is an owner-free instance of Echo's refinement.
    The callback enters decoded function 13 and executes its helper.
    The combined machine uses a coarser fault type, so the comparison
    preserves the failing branch without retaining diagnostic text. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Mutex.Echo
open Raw.Full.SharedHeap HostLive HostBox
open EchoLock (Request V)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {stmt : Schema.Stmt} {u : EchoLock.Frame} {q : Request}
    {b : Raw.Budget} {n : Nat} {obs : Obs} {i tag : Nat} {v : V}

def record (p : Schema.Program) (b : Raw.Budget) (n : Nat) (q : Request) : Callback V :=
  fun old _ => match EchoLock.run p b n q old with
    | .error _ => .error .invalid
    | .ok pair => .ok pair

def stats (p : Schema.Program) (v : V) : Prop :=
  Raw.Full.StatsRefinement.Valid p 2 v ∧ v.owners = []

def captures (p : Schema.Program) (stmt : Schema.Stmt) (qs : List Request) : Prop :=
  ∀ q ∈ qs, q.id = 1 ∧ ∃ u, EchoLock.capture p stmt u = some q

abbrev Pool (obs : Obs) := Tasks.Pool (Frame (Pc V)) (Payload V obs)
abbrev State (obs : Obs) := Tasks.State (Frame (Pc V)) (Payload V obs) Raw.Full.Fault

/-- Observe the actual under-lock action through the just-published
    payload, resuming the external continuation only on success. -/
def project (r : Pool obs) (i tag j : Nat) (k : Pc V) : EchoLock.State → State obs
  | .running a =>
    match a.cells.read j with
    | some ⟨.mutex,2,after⟩ =>
      .running ((r.resume i tag (.task k)).replaceCell j (some ⟨.mutex,2,.value after⟩))
    | _ => .fault .invalid
  | _ => .fault .invalid

/-- No minimum budget or refinement premise is needed to compare both
    dispatchers, including the case where the callback fails. -/
theorem equivalent [DecidableEq (Payload V obs)] {pc k : Pc V} {r : Pool obs}
    {out : State obs} {raw : EchoLock.Pool} {D : Driver (Pc V) (Payload V obs) obs}
    (m : EchoLock.Machine) (model : EchoLock.Model) (cont : EchoLock.K)
    (capture : EchoLock.capture p stmt u = some q)
    (issue : D.issue pc = .schedule (.withLock q.id 2 (lock (record p b n q) k)))
    (found : r.cells.read q.id = some ⟨.mutex,2,.value v⟩)
    (present : raw.cells.read q.id = some ⟨.mutex,2,v⟩) :
    Tasks.Fire (machine p D) r i tag ((machine p D).dispatch (.task pc)) out ↔
    ∃ z, Tasks.Fire m raw i tag (EchoLock.request model p b n stmt u cont) z ∧
      out = project r i tag q.id k z := by
  rw [fire issue found]
  simp only [EchoLock.fire capture present,exists_eq_left]
  have same (o : Tasks.Oracle) : committed r i tag q.id k (record p b n q v o) =
      project r i tag q.id k (EchoLock.commit raw i tag u cont q.id (EchoLock.run p b n q v)) := by
    unfold record
    cases EchoLock.run p b n q v with
    | error => rfl
    | ok pair =>
      obtain ⟨after,result⟩ := pair
      rw [EchoLock.commit,project,EchoLock.contents]
      rfl
  exact ⟨fun ⟨o,h⟩ => h.trans (same o),fun h => ⟨fun _ => false,h.trans (same _).symm⟩⟩

theorem total (yes : EchoLock.Record.recognized p = true)
    (ok : EchoLock.capture p stmt u = some q)
    (depth : 2 ≤ b.depth) (steps : 26 ≤ b.steps) (fuel : 26 ≤ n) :
    Total (stats p) (record p b n q) := by
  obtain ⟨f,g,fp,gp,h⟩ := EchoLock.Record.structural yes
  intro old valid o
  obtain ⟨after,x,ran,kept⟩ := EchoLock.Record.maintains h ok depth steps fuel old
    ((EchoLock.invariant h.stats old).mpr valid.1)
  exact ⟨after,x,by simp [record,ran],(EchoLock.invariant h.stats after).mp kept,
    EchoLock.statsFree kept⟩

/-- In the initial task pool the allocated mutex gets identifier one.
    The two lists are pre-captured job inputs, not a model of all of
    Echo's network service. They can have any lengths or interleaving. -/
theorem fromBytes {bs : List UInt8} (ok : EchoLock.Record.verifyLock bs = true) :
    ∃ p stmt next, (∀ a, Raw.Represents bs a ↔ a = p) ∧
      EchoLock.locate p = some (stmt,next) ∧ stmt = ⟨EchoLock.kind,47,stmt.span⟩ ∧
      ∀ (obs : Obs) [DecidableEq (Payload V obs)] (b : Raw.Budget) (n : Nat),
      2 ≤ b.depth → 26 ≤ b.steps → 26 ≤ n →
      ∀ old left right, EchoLock.statsValue old = true →
      captures p stmt left → captures p stmt right →
      ∀ (s : Raw.Full.SharedHeap.State) xs ys, Good s → s.refs.Perm (xs ++ ys) →
      Verified p obs (stats p) old (left.map (record p b n)) (right.map (record p b n)) xs ys s := by
  simp only [EchoLock.Record.verifyLock,EchoLock.decodeExact,Option.any_eq_true,
    Bool.and_eq_true,Prod.exists] at ok
  obtain ⟨p,read,⟨yes,_⟩,stmt,next,found,site⟩ := ok
  refine ⟨p,stmt,next,Raw.uniqueAt read,found,EchoLock.siteExact site,?_⟩
  intro obs inst b n depth steps fuel old left right init l r s xs ys good refs
  obtain ⟨f,g,fp,gp,h⟩ := EchoLock.Record.structural yes
  have safeList (qs : List Request) (captured : captures p stmt qs) :
      safe (stats p) (qs.map (record p b n)) := by
    intro op mem
    obtain ⟨q,present,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,u,hit⟩ := captured q present
    exact total yes hit depth steps fuel
  exact checked ⟨(EchoLock.invariant h.stats old).mp init,EchoLock.statsFree init⟩
    (safeList _ l) (safeList _ r) good refs

#print axioms equivalent
#print axioms total
#print axioms fromBytes
end Makoto.S1.HostReserve.VC.Scheduled.Mutex.Echo
