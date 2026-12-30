import HostMixedShutdownGuardsProgress
import HostMixedShutdownGuardsTrail

/-! Follow the counter, short-circuit guard and increment in a parser.
    Other local writes may only preserve the extent and current index. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.FrameLoop
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

inductive Tag where
  | start | zero | ready | compare | test | body | load | inc | done
deriving DecidableEq

variable {p : Schema.Program} {g f : Func} {x y z : Tag}
    {s t : Store} {m u : Mem} {a : Advice} {b : Budget}
    {k : StmtKind} {i j n : Nat} {sp : Span} {d e : Full.Change}
    {h r : Watch} {c v : Config Block} {xs ys body : Raw.Block}
    {tail : Spine Block} {l : Loop}

def stable : Tag → Bool
  | .ready | .body | .done => true
  | _ => false

def joinTag : Tag → Tag
  | .ready => .test
  | other => other

def linear : StmtKind → Bool
  | .Let .. | .Assign .. | .BoundsCheck .. => true
  | _ => false

def zero : StmtKind := .Let 2 (.Use (.Const (.Int "0" .Usize)))
def compare : StmtKind := .Let 6 (.Binary .Lt (.Copy 2) (.Copy 1))
def copyFlag : StmtKind := .Let 5 (.Use (.Copy 6))
def stop : StmtKind := .Let 5 (.Use (.Const (.Bool false)))
def load : StmtKind := .Let 11 (.Load ⟨2,[]⟩)
def bump : StmtKind := .Let 12 (.Binary .Add (.Copy 11) (.Const (.Int "1" .Usize)))
def put : StmtKind := .Assign ⟨2,[]⟩ (.Copy 12)

def quiet (k : StmtKind) : Bool := decide (1 ∉ Calls.touched k ∧ 2 ∉ Calls.touched k)

def localTag (x : Tag) (k : StmtKind) : Option Tag :=
  match x,k with
  | .start, .Let 2 (.Use (.Const (.Int "0" .Usize))) => some .zero
  | .ready, .Let 6 (.Binary .Lt (.Copy 2) (.Copy 1)) => some .compare
  | .compare, .Let 5 (.Use (.Copy 6)) => some .test
  | .ready, .Let 5 (.Use (.Const (.Bool false))) => some .test
  | .body, .Let 11 (.Load ⟨2,[]⟩) => some .load
  | .load, .Let 12 (.Binary .Add (.Copy 11) (.Const (.Int "1" .Usize))) => some .inc
  | .inc, .Assign ⟨2,[]⟩ (.Copy 12) => some .ready
  | _,_ => if stable x && quiet k then some x else none

inductive Rule : Tag → StmtKind → Tag → Prop
  | init : Rule .start zero .zero
  | test : Rule .ready compare .compare
  | set : Rule .compare copyFlag .test
  | no : Rule .ready stop .test
  | fetch : Rule .body load .load
  | add : Rule .load bump .inc
  | write : Rule .inc put .ready
  | keep {x : Tag} {k : StmtKind} (idle : stable x = true) (far : quiet k = true) : Rule x k x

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
end Makoto.S1.Raw.EchoBudget.Guards.FrameLoop
