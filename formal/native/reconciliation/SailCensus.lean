import SailSites
import RetailFetch

/-! Count branch occurrences in the 33 checked PC pieces, without
evaluating the native step runner or expanding the instruction list. -/
namespace NiuePay.SailCensus
open RetailTrace (Piece emit stream consecutive select)
open RetailTraceData (pieces)
open HiddenRegisters (sites)
open SailControl (isBranch)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

/-- A bit per instruction slot, checked against both positive and
negative cases. It is used only at addresses in the site inventory. -/
def index (pc : Nat) := (pc-0x100174000)/4

def flags : Nat := sites.foldl (fun m s =>
  if isBranch s.2 then m ||| (1 <<< index s.1) else m) 0

def marked (pc : Nat) := flags.testBit (index pc)

theorem inventory : sites.all (fun s => marked s.1 == isBranch s.2) = true := by
  decide +kernel

def tally (p : Nat → Bool) : Piece → Nat
  | .span first n => (consecutive first n).countP p
  | .pair a b => tally p a + tally p b
  | .times n a => n * tally p a
  | .choices n bits a b => (select n bits (tally p a) (tally p b)).sum

theorem piece (p : Nat → Bool) (s : Piece) : (emit s).countP p = tally p s := by
  induction s with
  | span => rfl
  | pair _ _ a b => rw [emit,List.countP_append,a,b,tally]
  | times _ _ a => rw [emit,List.countP_flatten,List.map_replicate,List.sum_replicate_nat,a,tally]
  | choices _ _ _ _ a b =>
    simp only [emit,tally,List.countP_flatten,select,List.map_map,Function.comp_def,
      apply_ite (List.countP p),a,b]

theorem total (p : Nat → Bool) (ss : List Piece) :
    (stream ss).countP p = (ss.map (tally p)).sum := by
  simp only [stream,List.countP_flatMap,Function.comp_def,piece]

theorem visits : (stream pieces).countP marked = 183729 := by
  rw [total]
  decide +kernel

#print axioms inventory
#print axioms piece
#print axioms total
#print axioms visits
end NiuePay.SailCensus
