import LoanStepSyntax

/-! The four overflow columns represent x and three array lengths.
The result obligation adds the returned byte. Its conclusion is already
an assignment premise, so its normalized counterexample is false. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Step
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.CoreVC.Native
open Lengths.SourceValues (Octet ValidPair)
open MakotoPkg.m_main (T_Pair)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000


def column (n x a d q : Int) := [n,x,a,d,q]

def boundAbove := column 255 (-1) 0 0 0
def boundBelow := column 0 1 0 0 0
def positive := column (-1) 1 0 0 0

def lengths := [column 0 0 0 0 1,column 0 0 0 1 0,column 0 0 1 0 0]
def restored := [column 0 0 1 (-1) 0,column 0 0 (-1) 1 0,
  column 0 0 0 1 (-1),column 0 0 0 (-1) 1]

def domain := lengths ++ [boundAbove,boundBelow,positive] ++ restored

def lower := column 0 (-1) 0 0 0
def upper := column (-257) 1 0 0 0

def matrices : Rule → Signed
  | .overflow => [domain ++ [lower],domain ++ [positive,upper]]
  | .result => [[[-1,0,0,0,0,0]]]

def width : Rule → Nat
  | .overflow => 4
  | .result => 5

def sent (r : Rule) : Makoto.S1.Bridge.LoanGoals.LoanWeights.Prepared := some (width r,Prefix.concrete (matrices r))

def InRange (ws : List Weights) := ws.all (fun v => v.all (fun w => w.toNat < 2^63)) = true

def Run (r : Rule) (ws : List Weights) :=
  InRange ws ∧ ShortWire.verify 8192 (sent r) ws = some ()

def Unreachable (r : Rule) :=
  ∀ xs, List.length xs = width r →
    TranslateRoots.Refutes xs (Prefix.concrete (matrices r))

theorem refutation {r : Rule} {ws : List Weights} (verified : Run r ws) :
    Unreachable r := by
  intro xs size
  exact Sparse.refutes Makoto.S1.CoreVC.Native.Example.kernel verified.2 rfl verified.1 xs size

private theorem shared {x : Int} (fit : Octet x) (pos : x > 0) :
    Passes [x,2,2,2] (domain.map Prefix.rowOf) := by
  simp [Passes,domain,restored,boundAbove,boundBelow,positive,lengths,
        column,Prefix.rowOf,value,dot]
  unfold Octet at fit
  omega

private theorem under {x : Int} (bad : x-1 < 0) :
    Passes [x,2,2,2] ([lower].map Prefix.rowOf) := by
  simp [Passes,lower,column,Prefix.rowOf,value,dot]
  omega

private theorem over {x : Int} (bad : 255 < x-1) :
    Passes [x,2,2,2] ([positive,upper].map Prefix.rowOf) := by
  simp [Passes,positive,upper,column,Prefix.rowOf,value,dot]
  omega

private theorem combineRows {xs left right} (a : Passes xs (List.map Prefix.rowOf left))
    (b : Passes xs (List.map Prefix.rowOf right)) :
    Passes xs ((left ++ right).map Prefix.rowOf) := by
  rw [List.map_append]
  intro row mem
  rcases List.mem_append.mp mem with h|h
  · exact a row h
  · exact b row h

theorem overflow (impossible : Unreachable .overflow) : Obligation .overflow := by
  intro x _ _ _ fit _ pos _ _ _
  have start := shared fit pos
  have noneLeft := impossible [x,2,2,2] rfl
  constructor
  · apply Int.le_of_not_gt
    intro bad
    exact noneLeft _ List.mem_cons_self (combineRows start (under bad))
  · apply Int.le_of_not_gt
    intro bad
    exact noneLeft _ (List.mem_cons_of_mem _ List.mem_cons_self) (combineRows start (over bad))

theorem assignment : Obligation .result := by
  intro _ _ _ _ _ _ _ _ _ _ _ assigned _
  exact assigned

theorem arithmetic {r : Rule} {ws : List Weights} (verified : Run r ws) :
    Unreachable r ∧ Form r := by
  have impossible := refutation verified
  refine ⟨impossible,?_⟩
  rw [elaborated]
  cases r with
  | overflow => exact overflow impossible
  | result => exact assignment

#print axioms refutation
#print axioms overflow
#print axioms assignment
#print axioms arithmetic
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Step
