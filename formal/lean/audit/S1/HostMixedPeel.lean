import HostMixedLocations

/-! Check all allocation alternatives before the first scheduler
    choice. Each successful check removes one deterministic turn from
    the selected schedule, including the alternate wrapper exit. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8192


namespace Startup.Offset
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Tasks.Transport (Agrees action)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {b : Raw.Budget}
    {q u : Mutex.Start} {k n : Nat} {o : Heap.Oracle} {m d : Mutex.Machine}
    {a : HostBox.Request emptyObs} {s : Clock.Setup} {worker : Raw.Budget}


namespace Answers
variable {r : Mutex.Table} {o u : Heap.Oracle} {i tag : Nat} {w : Wrap}
    {start x z : PoolState emptyObs} {rest : Mutex.Machine}


open Mutex.Accept.Choices (Solo)
variable {t : Mutex.Table} {v : Mutex.Start}

def readyAt (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle)
    (rest : Mutex.Machine) (q : Mutex.Start) :=
  match wrapper p b q with
  | none => true
  | some w => finished p b o rest q w

def scan (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle) (rest : Mutex.Machine) :
    Nat → Mutex.Table → Mutex.Start → Bool
  | 0,_,_ => true
  | n+1,r,q =>
    readyAt p b o rest q &&
      match (machine p b o rest).dispatch q with
      | .newCell c k =>
        let v := k r.cells.next
        scan p b o rest n (Clock.installed r c v) v
      | .next u => scan p b o rest n (r.resume 1 10 u) u
      | _ => true

theorem reachedAfter (only : Solo r q) (size : r.tasks.next = 2)
    (paid : scan p b o rest n r q = true)
    (path : Tasks.Reachable (machine p b o rest) (.running r) (.running t))
    (live : t.tasks.read i = some (.live tag v)) (site : wrapper p b v = some w) :
    let run := machine p b o rest
    Tasks.Reachable run (advance run n r q) (.running t) ∨
      t.tasks.next = 2 ∧ finished p b o rest v w = true := by
  induction n generalizing r q with
  | zero => exact .inl path
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at paid
    obtain ⟨current,paid⟩ := paid
    dsimp only
    rw [advance]
    have prior := front path
    rcases prior with first | ⟨u,next,later⟩
    · cases first
      obtain ⟨rfl,rfl,rfl⟩ := selected only live
      exact .inr ⟨size,by simpa [readyAt,site] using current⟩
    cases act : (machine p b o rest).dispatch q with
    | next u =>
      cases (only.go act _).mp next
      rw [act] at paid
      exact ih (only.resume u) size paid later
    | newCell c k =>
      cases (only.allocate act _).mp next
      rw [act] at paid
      exact ih (r := Clock.installed r c (k r.cells.next))
        (only.resume _) size paid later
    | ret x =>
      cases (only.returns act _).mp next
      rcases front later with eq | ⟨_,go,_⟩
      · contradiction
      cases go
    | fault why =>
      cases (failed only act _).mp next
      rcases front later with eq | ⟨_,go,_⟩
      · contradiction
      cases go
    | _ => exact .inl path

def length (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle)
    (rest : Mutex.Machine) (q : Mutex.Start) (n : Nat) :=
  if scan p b o rest n (Clock.pool q) q then n else 0

theorem paid (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle)
    (rest : Mutex.Machine) (q : Mutex.Start) (n : Nat) :
    scan p b o rest (length p b o rest q n) (Clock.pool q) q = true := by
  unfold length
  split
  · assumption
  · rfl

#print axioms reachedAfter
#print axioms paid
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
