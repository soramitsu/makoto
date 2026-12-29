import HostCellRelayBoundary

/-! A complete search bound for the ordinary scan. At that bound
    a refusal has a precise cause in the checked rules. Increasing
    the bound cannot alter any answer or rescue a rejected route. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table generic)
open Constructor.Entry.Transcript (agrees later unused)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Mutex.Chain} {f : Func} {q u v : Start}
    {xs : List Nat} {n : Nat} {o : Heap.Oracle} {rs : Race.Tape}

variable {reply : Reply} {k : Nat}

def decidePath (p : Schema.Program) (f : Func) (q : Start) :=
  scan p f (fuel q) q

theorem scanAt :
    scan p f n q = some (xs,u,reply) ↔
    Mutex.Accept.vacant q.data = true ∧ walk p f n q = some (xs,u) ∧
    classify p u (Suffix.seen root.budget p f xs q) = some reply := by
  refine ⟨scanned,?_⟩
  rintro ⟨free,walked,last⟩
  simp [scan,free,walked,last,guard]

theorem Segment.room (steps : Segment p f q xs u) : xs.length < fuel q := by
  have le := steps.checked.2
  unfold fuel at *
  omega

theorem discovered (ok : scan p f n q = some (xs,u,reply)) :
    Segment p f q xs u ∧ endpoint u = true ∧
    (∀ k, scan p f k q = if xs.length < k then some (xs,u,reply) else none) := by
  obtain ⟨free,walked,last⟩ := scanned ok
  obtain ⟨ys,z,steps,stopped⟩ := reach p f q
  rcases stopped with found|bad
  · rw [steps.stop found n] at walked
    split at walked <;> try contradiction
    cases walked
    refine ⟨steps,found,?_⟩
    intro k
    split
    · rename_i enough
      exact scanAt.mpr ⟨free,by rw [steps.stop found k,if_pos enough],last⟩
    rename_i low
    have miss := steps.stop found k
    rw [if_neg low] at miss
    simp [scan,miss]
  rw [steps.refused bad n] at walked
  contradiction

theorem exactBound :
    decidePath p f q = some (xs,u,reply) ↔ ∃ n, scan p f n q = some (xs,u,reply) := by
  refine ⟨fun ok => ⟨fuel q,ok⟩,?_⟩
  rintro ⟨n,ok⟩
  obtain ⟨segment,_,all⟩ := discovered ok
  rw [decidePath,all,if_pos segment.room]

def Trouble (p : Schema.Program) (f : Func) (q : Start) :=
  Mutex.Accept.vacant q.data = false ∨
    ∃ xs u, Segment p f q xs u ∧ (Miss p f u ∨
      (endpoint u = true ∧ classify p u (Suffix.seen root.budget p f xs q) = none))

theorem rejected : decidePath p f q = none ↔ Trouble p f q := by
  constructor
  · intro no
    cases free : Mutex.Accept.vacant q.data with
    | false => exact .inl free
    | true =>
      obtain ⟨xs,u,steps,last⟩ := reach p f q
      refine .inr ⟨xs,u,steps,?_⟩
      rcases last with ready|bad
      · refine .inr ⟨ready,?_⟩
        cases hit : classify p u (Suffix.seen root.budget p f xs q) with
        | none => rfl
        | some reply =>
          have walked := steps.stop ready (fuel q)
          rw [if_pos steps.room] at walked
          have ok := (scanAt.mpr ⟨free,walked,hit⟩)
          rw [decidePath,ok] at no
          contradiction
      exact .inl bad
  rintro (busy|⟨xs,u,steps,bad|⟨last,no⟩⟩)
  · simp [decidePath,scan,busy,guard]
  · simp [decidePath,scan,steps.refused bad]
  have stop := steps.stop last (fuel q)
  rw [if_pos steps.room] at stop
  simp [decidePath,scan,stop,no]

#print axioms scanAt
#print axioms Segment.room
#print axioms discovered
#print axioms exactBound
#print axioms rejected
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Entry.Socket
