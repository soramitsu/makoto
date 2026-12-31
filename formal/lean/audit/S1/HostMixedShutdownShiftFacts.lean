import HostMixedShutdownShiftRules

/-! The count is the suffix length remaining at entry. A guard
    observes either the zero index or the successor of the last
    index whose body was entered. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.ShiftLoop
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

structure Slots (s : Store) (n len : Nat) : Prop where
  count : s.locals[6]? = some (number n .Usize)
  requested : s.locals[5]? = some (number len .Usize)
  cap : len ≤ bytes

def Next (h : Watch) (n len : Nat) :=
  ∃ prev rest, h.here = prev :: rest ∧ prev.next (.shift n len) = true

def Seen (h : Watch) (n len : Nat) := ∃ rest, h.here = .seen (.shift n len)::rest

inductive Facts (f : Func) (h : Watch) : Tag → Store → Prop
  | start {s : Store} {k n : Nat} (one : s.locals[1]? = some (number k .Usize))
      (two : s.locals[2]? = some (number n .Usize)) (inside : k ≤ n) (cap : n ≤ bytes) :
      Facts f h .start s
  | init {s : Store} {k n : Nat} (one : s.locals[1]? = some (number k .Usize))
      (two : s.locals[2]? = some (number n .Usize)) (inside : k ≤ n) (cap : n ≤ bytes)
      (base : s.locals[3]? = some (number 0 .Usize)) : Facts f h .init s
  | diff {s : Store} {len : Nat} (base : s.locals[3]? = some (number 0 .Usize))
      (left : s.locals[4]? = some (number len .Usize)) (cap : len ≤ bytes) : Facts f h .diff s
  | size {s : Store} {len : Nat} (base : s.locals[3]? = some (number 0 .Usize))
      (left : s.locals[5]? = some (number len .Usize)) (cap : len ≤ bytes) : Facts f h .size s
  | zero {s : Store} {len : Nat} (slots : Slots s 0 len) : Facts f h .zero s
  | ready {s : Store} {n len : Nat} (slots : Slots s n len) (next : Next h n len) : Facts f h .ready s
  | test {s : Store} {n len : Nat} (slots : Slots s n len) (next : Next h n len)
      (hit : read s 6 4 (.Copy 7) = some (.shift n len)) : Facts f h .test s
  | body {s : Store} {n len : Nat} (slots : Slots s n len) (past : Seen h n len)
      (inside : n < len) : Facts f h .body s
  | sum {s : Store} {n len : Nat} {d : Full.Change} (slots : Slots s n len) (past : Seen h n len)
      (inside : n < len) (inc : perform f s increment = .ok d) : Facts f h .sum d.data
  | done {s : Store} : Facts f h .done s

theorem Slots.keep (slots : Slots s n len) (ok : apart k = true) (hit : Calls.inside f s k = .ok d) :
    Slots d.data n len := by
  obtain ⟨five,six⟩ := of_decide_eq_true ok
  exact ⟨(Calls.insideSame six hit).2.trans slots.count,
    (Calls.insideSame five hit).2.trans slots.requested,slots.cap⟩

theorem Facts.keep (prior : Facts f h x s) (allowed : stable x = true)
    (ok : apart k = true) (hit : Calls.inside f s k = .ok d) : Facts f h x d.data := by
  cases prior with
  | ready slots edge => exact .ready (slots.keep ok hit) edge
  | body slots past inside => exact .body (slots.keep ok hit) past inside
  | done => exact .done
  | _ => contradiction

#print axioms Slots.keep
#print axioms Facts.keep
end Makoto.S1.Raw.EchoBudget.Guards.ShiftLoop
