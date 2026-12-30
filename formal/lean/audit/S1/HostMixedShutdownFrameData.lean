import HostMixedShutdownFrameRules

/-! The watch and live usize slots agree at each program phase.
    Retain the intermediate evaluations for the two compound writes. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.FrameLoop
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g f : Func} {x y z : Tag}
    {s t : Store} {m u : Mem} {a : Advice} {b : Budget}
    {k : StmtKind} {i j n : Nat} {sp : Span} {d e : Full.Change}
    {h r : Watch} {c v : Config Block} {xs ys body : Raw.Block}
    {tail : Spine Block} {l : Loop}

structure Slots (s : Store) (n : Nat) : Prop where
  index : s.locals[2]? = some (number n .Usize)
  cap : s.locals[1]? = some (number bytes .Usize)

def Next (h : Watch) (n : Nat) :=
  ∃ prev rest, h.here = prev :: rest ∧ prev.next (.frame n) = true

def Seen (h : Watch) (n : Nat) := n < bytes ∧ ∃ rest, h.here = .seen (.frame n) :: rest

inductive Facts (f : Func) (h : Watch) : Tag → Store → Prop
  | start {s : Store} (cap : s.locals[1]? = some (number bytes .Usize)) : Facts f h .start s
  | zero {s : Store} (slots : Slots s 0) : Facts f h .zero s
  | ready {s : Store} {n : Nat} (slots : Slots s n) (next : Next h n) : Facts f h .ready s
  | compare {s : Store} {n : Nat} {d : Full.Change} (slots : Slots s n) (next : Next h n)
      (cmd : perform f s FrameLoop.compare = .ok d) : Facts f h .compare d.data
  | test {s : Store} {n : Nat} (slots : Slots s n) (next : Next h n)
      (hit : read s 20 1 (.Copy 5) = some (.frame n)) : Facts f h .test s
  | stop {s : Store} (no : s.locals[5]? = some (bit false)) : Facts f h .test s
  | body {s : Store} {n : Nat} (slots : Slots s n) (past : Seen h n) : Facts f h .body s
  | load {s : Store} {n : Nat} {d : Full.Change} (slots : Slots s n) (past : Seen h n)
      (cmd : perform f s FrameLoop.load = .ok d) : Facts f h .load d.data
  | inc {s : Store} {n : Nat} {d e : Full.Change} (slots : Slots s n) (past : Seen h n)
      (cmd : perform f s FrameLoop.load = .ok d) (add : perform f d.data bump = .ok e) :
      Facts f h .inc e.data
  | done {s : Store} : Facts f h .done s

theorem Slots.keep (slots : Slots s n) (ok : quiet k = true) (hit : Calls.inside f s k = .ok d) :
    Slots d.data n := by
  obtain ⟨one,two⟩ := of_decide_eq_true ok
  exact ⟨(Calls.insideSame two hit).2.trans slots.index,(Calls.insideSame one hit).2.trans slots.cap⟩

theorem Facts.keep (h₀ : Facts f h x s) (allowed : stable x = true)
    (ok : quiet k = true) (hit : Calls.inside f s k = .ok d) : Facts f h x d.data := by
  cases h₀ with
  | ready slots edge => exact .ready (slots.keep ok hit) edge
  | body slots past => exact .body (slots.keep ok hit) past
  | done => exact .done
  | _ => contradiction

theorem Facts.step (h₀ : Facts f h x s) (rule : Rule x k y)
    (hit : Calls.inside f s k = .ok d) : Facts f h y d.data := by
  cases rule with
  | init =>
    cases h₀ with
    | start cap =>
      have value : compute s (.Use (.Const (.Int "0" .Usize))) = .ok (number 0 .Usize,s) := by
        have c : readOperand s (.Const (.Int "0" .Usize)) = some (number 0 .Usize,s) := by cbv
        rw [compute,c]
        rfl
      obtain ⟨index,rest⟩ := Guards.write (f := f) (flag := 2) hit value
      exact .zero ⟨index,(rest 1 (by decide)).trans cap⟩
  | test =>
    cases h₀ with
    | ready slots next => exact .compare slots next hit
  | set =>
    cases h₀ with
    | compare slots next cmd =>
      have one := slots.keep (f := f) (k := FrameLoop.compare) (by decide) cmd
      exact .test (one.keep (k := copyFlag) (by decide) hit) next
        (Guards.frame slots.index slots.cap cmd hit)
  | no =>
    have value : compute s (.Use (.Const (.Bool false))) = .ok (bit false,s) := by
      have c : readOperand s (.Const (.Bool false)) = some (bit false,s) := by cbv
      rw [compute,c]
      rfl
    exact .stop (Guards.write (f := f) (flag := 5) hit value).1
  | fetch =>
    cases h₀ with
    | body slots past => exact .load slots past hit
  | add =>
    cases h₀ with
    | load slots past cmd => exact .inc slots past cmd hit
  | write =>
    cases h₀ with
    | inc slots past cmd add =>
      obtain ⟨index,cap,next⟩ := frameStep slots.index slots.cap past.1 cmd add hit
      obtain ⟨rest,before⟩ := past.2
      exact .ready ⟨index,cap⟩ ⟨_,rest,before,next⟩
  | keep yes ok => exact h₀.keep yes ok hit

#print axioms Slots.keep
#print axioms Facts.keep
#print axioms Facts.step
end Makoto.S1.Raw.EchoBudget.Guards.FrameLoop
