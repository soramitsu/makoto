import LoanMachineTotal
import BorrowIndex

/-! Dispatch takes an exclusive two-element Pair array, reborrows
element one exclusively and element zero shared, then reaches two fan
calls and the nested slice writer with an intervening mutation. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Dispatch
open CoreVC.Native
open Fixture Example
open Sequence.Demo (atIndex header initiated reheader)
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 12000000

def borrower := header (dispatcher 0)
def route : Route := fun _ _ _ => ⟨8,none,[],[param 0 true],[]⟩
def domain (i : Nat) := i = 8
def input (x y u v : Row) : Active := ⟨8,outerInput x y u v⟩

theorem compatible (p : Schema.Program) (k : Nat) :
    Compatible p (atIndex k) route domain := by
  rintro i f (rfl : i = 8) seen s start j xs _
  change some borrower = some f at seen
  cases seen
  obtain ⟨x,y,u,v,rfl⟩ := dispatchInputs (reheader (d := (atIndex k).toWorld) start rfl)
  exact ⟨rfl,borrower,rfl,rfl⟩

theorem run {k : Nat} {p : Schema.Program} {t : Bridge.State} {a : Machine.Config}
    (all : Sequence.Entire (atIndex k)) (x y u v : Row)
    (free : pendingCalls a.stack = []) (h : Machine.Safe p t a) :
    Runs p (atIndex k) route domain (input x y u v) borrower a t := by
  obtain ⟨n,fin⟩ := h
  exact ⟨n,total all (compatible p k) rfl rfl (initiated k x y u v) free fin⟩

/-- A real return updates the second Pair, including a value sourced
from the first Pair. The equality is parametric in all four rows. -/
def postLeft (y u : Row) := {u with a := y.flag,c := 8,flag := 9}
def postRight (y v : Row) := {v with a := y.flag,b := 8,flag := 9}
def updated (x y u v : Row) := input x y (postLeft y u) (postRight y v)

def wrap (x y u v : Row) : Memory := ⟨input x y u v,[]⟩

def invoke (o : Choice) (j : Nat) (xs : List Int) (a : Bridge.State) (z : Int)
    (x y u v : Row) : Option Memory := do
  let m ← act (atIndex 1) route o (wrap x y u v) (.push j xs)
  act (atIndex 1) route o m (.pop ⟨j,xs,a,z⟩)

#print axioms compatible
#print axioms run
end Makoto.S1.Loans.Nested.Borrow.Joint.Dispatch
