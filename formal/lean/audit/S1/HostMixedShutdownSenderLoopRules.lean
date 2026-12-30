import HostMixedShutdownGuardsProgress
import HostMixedShutdownSenderLogged

/-! The sender count is initialized once, advanced only on a
    positive send and compared to the same request at each guard.
    Report writes may not change the count or pending status. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.SendLoop
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192


inductive Tag where
  | start | zero | ready | test | body | status | copied | checked | positive | amount | sum | done
deriving DecidableEq

variable {p : Schema.Program} {g f : Func} {x y z : Tag}
    {s t : Store} {m u : Mem} {a : Advice} {b : Budget}
    {k : StmtKind} {i j n len : Nat} {sp : Span} {d e : Full.Change}
    {h r : Watch} {c v : Config Block} {xs ys body : Raw.Block}
    {tail : Spine Block} {l : Loop}


def stable : Tag → Bool
  | .ready | .body | .copied | .done => true
  | _ => false

def linear : StmtKind → Bool
  | .Let .. | .Assign .. => true
  | _ => false

def zero : StmtKind := .Let 4 (.Use (.Const (.Int "0" .Usize)))
def compare : StmtKind := .Let 5 (.Binary .Lt (.Copy 4) (.Copy 2))
def copyStatus : StmtKind := .Let 8 (.Use (.Copy 7))
def failed : StmtKind := .Let 11 (.Binary .Le (.Copy 8) (.Const (.Int "0" .I64)))
def amount : StmtKind := .Let 12 (.Cast (.Copy 8) .Usize false)
def add : StmtKind := .Let 13 (.Binary .Add (.Copy 4) (.Copy 12))
def put : StmtKind := .Assign ⟨4,[]⟩ (.Copy 13)

def quiet (k : StmtKind) : Bool :=
  decide (2 ∉ Calls.touched k ∧ 4 ∉ Calls.touched k ∧ 8 ∉ Calls.touched k)

def localTag (x : Tag) (k : StmtKind) : Option Tag :=
  match x,k with
  | .start, .Let 4 (.Use (.Const (.Int "0" .Usize))) => some .zero
  | .ready, .Let 5 (.Binary .Lt (.Copy 4) (.Copy 2)) => some .test
  | .status, .Let 8 (.Use (.Copy 7)) => some .copied
  | .copied, .Let 11 (.Binary .Le (.Copy 8) (.Const (.Int "0" .I64))) => some .checked
  | .positive, .Let 12 (.Cast (.Copy 8) .Usize false) => some .amount
  | .amount, .Let 13 (.Binary .Add (.Copy 4) (.Copy 12)) => some .sum
  | .sum, .Assign ⟨4,[]⟩ (.Copy 13) => some .ready
  | _,_ => if stable x && quiet k then some x else none

inductive Rule : Tag → StmtKind → Tag → Prop
  | init : Rule .start zero .zero
  | test : Rule .ready compare .test
  | copy : Rule .status copyStatus .copied
  | check : Rule .copied failed .checked
  | cast : Rule .positive amount .amount
  | sum : Rule .amount add .sum
  | write : Rule .sum put .ready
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
end Makoto.S1.Raw.EchoBudget.Guards.SendLoop
