import HostMixedShutdownGuardsProgress
import HostMixedShutdownWritebackLogged

/-! Slot 5 receives the remaining length and slot 6 starts at zero.
    The only permitted update to the live index adds one. The data
    copy and its bounds checks leave both counters unchanged. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.ShiftLoop
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

inductive Tag where
  | start | init | diff | size | zero | ready | test | body | sum | done
deriving DecidableEq

variable {p : Schema.Program} {g f : Func} {x y z : Tag}
    {s t : Store} {m u : Mem} {a : Advice} {b : Budget}
    {k : StmtKind} {i j n len : Nat} {sp : Span} {d e : Full.Change}
    {h r : Watch} {c v : Config Block} {xs ys body : Raw.Block}
    {tail : Spine Block} {l : Loop}

def stable : Tag → Bool
  | .ready | .body | .done => true
  | _ => false

def linear : StmtKind → Bool
  | .Let .. | .Assign .. | .BoundsCheck .. => true
  | _ => false

def first : StmtKind := .Let 3 (.Use (.Const (.Int "0" .Usize)))
def delta : StmtKind := .Let 4 (.Binary .Sub (.Copy 2) (.Copy 1))
def limit : StmtKind := .Let 5 (.Use (.Copy 4))
def index : StmtKind := .Let 6 (.Use (.Copy 3))
def compare : StmtKind := .Let 7 (.Binary .Lt (.Copy 6) (.Copy 5))
def increment : StmtKind := .Let 9 (.Binary .Add (.Copy 6) (.Const (.Int "1" .Usize)))
def put : StmtKind := .Assign ⟨6,[]⟩ (.Copy 9)

def apart (k : StmtKind) : Bool :=
  decide (5 ∉ Calls.touched k ∧ 6 ∉ Calls.touched k)

def localTag (x : Tag) (k : StmtKind) : Option Tag :=
  match x,k with
  | .start, .Let 3 (.Use (.Const (.Int "0" .Usize))) => some .init
  | .init, .Let 4 (.Binary .Sub (.Copy 2) (.Copy 1)) => some .diff
  | .diff, .Let 5 (.Use (.Copy 4)) => some .size
  | .size, .Let 6 (.Use (.Copy 3)) => some .zero
  | .ready, .Let 7 (.Binary .Lt (.Copy 6) (.Copy 5)) => some .test
  | .body, .Let 9 (.Binary .Add (.Copy 6) (.Const (.Int "1" .Usize))) => some .sum
  | .sum, .Assign ⟨6,[]⟩ (.Copy 9) => some .ready
  | _,_ => if stable x && apart k then some x else none

inductive Rule : Tag → StmtKind → Tag → Prop
  | init : Rule .start first .init
  | diff : Rule .init delta .diff
  | size : Rule .diff limit .size
  | count : Rule .size index .zero
  | test : Rule .ready compare .test
  | sum : Rule .body increment .sum
  | write : Rule .sum put .ready
  | keep {x : Tag} {k : StmtKind} (idle : stable x = true) (far : apart k = true) : Rule x k x

theorem localRule (ok : localTag x k = some y) : Rule x k y := by
  unfold localTag at ok
  split at ok
  all_goals try (cases ok; constructor)
  split at ok
  · rename_i h
    cases ok
    exact .keep (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h).2
  contradiction

#print axioms localRule
end Makoto.S1.Raw.EchoBudget.Guards.ShiftLoop
