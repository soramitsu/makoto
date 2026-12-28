import Acyclic
import FieldTotal
import Lean
namespace FieldWriter
open Norito.Native.Flow Norito.Release.Bounds Norito.Release.Acyclic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def table : Table := @0@
def env : Env := ⟨#[@1@,@2@],#[],#[],#[]⟩
def start := @1@
def site := @3@
def target := @2@
def cap := @4@
def bound := @5@
def limit (p d : Nat) : Option Nat := if p = site ∧ d = target then some cap else none
def op (p : Nat) := decodeOp env limit p (lookup table p)
def pcs := (List.range @6@).map fun n => start + 4*n
def successors (p : Nat) : List Nat := match op p with
  | some (.go q) => [q] | some (.choose a b) => [a,b]
  | some (.leafCall _ q _) => [q] | _ => []
def predecessors (p : Nat) := pcs.filter fun q => (successors q).contains p
def setupPCs : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23].map fun j => start + 4*j
def handoffChecked := (setupPCs.zip setupPCs.tail).all (fun (p,q) => predecessors q == [p]) &&
  (setupPCs.dropLast.map (fun p => (lookup table p).code) == [3506488319, 2835435508, 2835512317, 2432730109, 1035993120, 1031799776, 960520200, 872415432, 4181725192, 3942777119, 1409286689, 2852324339, 4181723144, 2852127732, 3107979267, 2432697312, 2852258785, 2852652002]) &&
  (setupPCs.getLast? == some site) && (setupPCs.head? == some start) &&
  (op site == some (.leafCall target (site+4) cap))
theorem argumentsChecked : handoffChecked = true := by decide +kernel
theorem credit : creditAt table start = bound := by decide +kernel
theorem ranked : certificate env limit table = true := by decide +kernel
def leaf (layout : Fin 3) (base mark cursor capacity : Int) (_history : List Nat) (p d n : Nat) : Prop :=
  p = site ∧ d = target ∧ handoffChecked = true ∧
  FieldProgress.NativeReturn layout.val base mark cursor capacity n
theorem nativeReturns (pick : List Nat → Nat → Bool) (layout : Fin 3) (base mark cursor capacity : Int)
    (hp : 0 ≤ mark ∧ mark < 18446744073709551616) (hc : 0 ≤ cursor ∧ cursor < 18446744073709551616)
    (hl : 0 ≤ capacity ∧ capacity < 18446744073709551616) (address : 0 ≤ base ∧ base+capacity < 18446744073709551616) :
    ∃ n, Returns op pick (leaf layout base mark cursor capacity) [] start n ∧ n ≤ bound := by
  rw [← credit]
  apply composed ranked pick _ _ [] start (by decide +kernel)
  intro hist p d k hk
  unfold limit at hk
  split at hk
  · rename_i good
    obtain ⟨r, hr, cost⟩ := FieldProgress.nativeReturns layout base mark cursor capacity hp hc hl address
    have same : k = cap := (Option.some.inj hk).symm
    exact ⟨r, ⟨good.1, good.2, argumentsChecked, hr⟩, same ▸ cost⟩
  · contradiction
theorem selfLoopRejected :
    ((decodeOp env limit site {(lookup table site) with code := 0x14000000}).map
    (Norito.Release.Acyclic.fits (creditAt table) (creditAt table site))).getD false = false := by decide +kernel
end FieldWriter
run_cmd do
  for n in [``FieldWriter.nativeReturns, ``FieldWriter.selfLoopRejected] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do throwError "unexpected axiom {ax}"
#print axioms FieldWriter.nativeReturns
