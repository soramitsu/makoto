import HostMixedShutdownSenderLoopRules

/-! Slot 4 is the count, slot 2 the immutable request, and slots
    7 and 8 the most recent signed host status. The watch records
    the count seen on the most recent successful loop test. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.SendLoop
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
  count : s.locals[4]? = some (number n .Usize)
  requested : s.locals[2]? = some (number len .Usize)
  cap : len ≤ bytes

def Next (h : Watch) (n len : Nat) :=
  ∃ prev rest, h.here = prev :: rest ∧ prev.next (.send n len) = true

def Seen (h : Watch) (n len : Nat) := ∃ rest, h.here = .seen (.send n len)::rest

inductive Facts (f : Func) (h : Watch) : Tag → Store → Prop
  | start {s : Store} {len : Nat}
      (req : s.locals[2]? = some (number len .Usize)) (cap : len ≤ bytes) : Facts f h .start s
  | zero {s : Store} {len : Nat} (slots : Slots s 0 len) : Facts f h .zero s
  | ready {s : Store} {n len : Nat} (slots : Slots s n len) (next : Next h n len) : Facts f h .ready s
  | test {s : Store} {n len : Nat} (slots : Slots s n len) (next : Next h n len)
      (hit : read s 5 1 (.Copy 5) = some (.send n len)) : Facts f h .test s
  | body {s : Store} {n len : Nat} (slots : Slots s n len) (past : Seen h n len) : Facts f h .body s
  | status {s : Store} {n len : Nat} {v : Int} (slots : Slots s n len) (past : Seen h n len)
      (here : s.locals[7]? = some (number v .I64)) : Facts f h .status s
  | copied {s : Store} {n len : Nat} {v : Int} (slots : Slots s n len) (past : Seen h n len)
      (here : s.locals[8]? = some (number v .I64)) : Facts f h .copied s
  | checked {s : Store} {n len : Nat} {v : Int} (slots : Slots s n len) (past : Seen h n len)
      (here : s.locals[8]? = some (number v .I64))
      (cmp : s.locals[11]? = some (bit (decide (v ≤ 0)))) : Facts f h .checked s
  | positive {s : Store} {n len : Nat} {v : Int} (slots : Slots s n len) (past : Seen h n len)
      (here : s.locals[8]? = some (number v .I64)) (pos : 0 < v) : Facts f h .positive s
  | amount {s : Store} {n len part : Nat} (slots : Slots s n len) (past : Seen h n len)
      (here : s.locals[12]? = some (number part .Usize)) (pos : 0 < part) : Facts f h .amount s
  | sum {s : Store} {n len part : Nat} (slots : Slots s n len) (past : Seen h n len)
      (here : s.locals[13]? = some (number (n+part : Nat) .Usize))
      (pos : 0 < part) : Facts f h .sum s
  | done {s : Store} : Facts f h .done s

theorem Slots.keep (slots : Slots s n len) (ok : quiet k = true) (hit : Calls.inside f s k = .ok d) :
    Slots d.data n len := by
  obtain ⟨two,four,_⟩ := of_decide_eq_true ok
  exact ⟨(Calls.insideSame four hit).2.trans slots.count,
    (Calls.insideSame two hit).2.trans slots.requested,slots.cap⟩

theorem Facts.keep (prior : Facts f h x s) (allowed : stable x = true)
    (ok : quiet k = true) (hit : Calls.inside f s k = .ok d) : Facts f h x d.data := by
  cases prior with
  | ready slots edge => exact .ready (slots.keep ok hit) edge
  | body slots past => exact .body (slots.keep ok hit) past
  | copied slots past here =>
    have still := (Calls.insideSame (of_decide_eq_true ok).2.2 hit).2
    exact .copied (slots.keep ok hit) past (still.trans here)
  | done => exact .done
  | _ => contradiction

#print axioms Slots.keep
#print axioms Facts.keep
end Makoto.S1.Raw.EchoBudget.Guards.SendLoop
