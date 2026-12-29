import HostMixedQueries

/-! For a service with stable dispatch, compute the exact entry
    ceilings that pass the alternative checks in one traversal.
    A wrapper at tick t consults the outer oracle precisely above t. -/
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


def permits (n : Nat) : Option Nat → Bool
  | none => true
  | some t => decide (n ≤ t)

def both : Option Nat → Option Nat → Option Nat
  | none,y => y
  | x,none => x
  | some x,some y => some (min x y)

theorem permitted (n : Nat) (x y : Option Nat) :
    permits n (both x y) = (permits n x && permits n y) := by
  cases x <;> cases y <;> simp [permits,both,Nat.le_min]

def earliest (depth : Nat) (q : Mutex.Start) : Raw.Budget := ⟨q.ctrl.ticks+1,depth⟩

def bound (p : Schema.Program) (depth : Nat) (o : Heap.Oracle)
    (rest : Mutex.Machine) (q : Mutex.Start) : Option Nat :=
  if readyAt p (earliest depth q) o rest q then none else some q.ctrl.ticks

theorem exactly (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle)
    (rest : Mutex.Machine) (q : Mutex.Start) :
    readyAt p b o rest q = permits b.steps (bound p b.depth o rest q) := by
  by_cases room : q.ctrl.ticks < b.steps
  · have same : readyAt p b o rest q = readyAt p (earliest b.depth q) o rest q := by
      unfold readyAt
      cases hit : wrapper p b q with
      | some w =>
        obtain ⟨same,reply⟩ := Clock.sameWrapper (budget := earliest b.depth q) (q := q)
          room (Nat.lt_succ_self _) rfl p w (fun i => !o i)
        rw [same,hit]
        simp only [finished,flipped,reply]
      | none =>
        cases other : wrapper p (earliest b.depth q) q with
        | none => rfl
        | some w =>
          have same := (Clock.sameWrapper (budget := earliest b.depth q) (q := q)
            room (Nat.lt_succ_self _) rfl p w o).1
          rw [same,hit] at other
          contradiction
    rw [same]
    simp only [bound]
    split <;> simp_all [permits,Nat.not_le_of_lt room]
  have absent : wrapper p b q = none := by
    cases hit : wrapper p b q with
    | none => rfl
    | some w =>
      obtain ⟨_,_,_,_,call,_⟩ := (verified hit).call
      exact False.elim (room call.room)
  simp only [readyAt,absent,bound]
  split <;> simp [permits,Nat.le_of_not_lt room]

def threshold (p : Schema.Program) (depth : Nat) (o : Heap.Oracle) (rest : Mutex.Machine) :
    Nat → Mutex.Table → Mutex.Start → Option Nat
  | 0,_,_ => none
  | n+1,r,q =>
    both (bound p depth o rest q)
      (match rest.dispatch q with
      | .newCell c k =>
        let v := k r.cells.next
        threshold p depth o rest n (Clock.installed r c v) v
      | .next u => threshold p depth o rest n (r.resume 1 10 u) u
      | _ => none)

theorem criterion (stable : machine p b o rest = rest) (n : Nat) (r : Mutex.Table)
    (q : Mutex.Start) :
    scan p b o rest n r q = permits b.steps (threshold p b.depth o rest n r q) := by
  induction n generalizing r q with
  | zero => rfl
  | succ n ih =>
    rw [scan,threshold,stable,permitted,exactly]
    cases rest.dispatch q <;> simp only [ih,permits]

#print axioms permitted
#print axioms exactly
#print axioms criterion
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
