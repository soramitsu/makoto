import HostMixedReceiptByteColumns

/-! Three observations of a literal list after a constant interval
    update. An empty interval keeps all elements. A nonempty suffix
    supplies an equality for each position at or above the start. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open Ukehi

namespace Receipts.Subgoals
open NativeProof EvidenceReplay

def assigned : Term → Option (Int × Int × Int)
  | .all _ _ (.bin .imp (.bin .and (.bin .le (.int l) _) (.bin .lt _ (.int r)))
      (.bin .eq (.get ..) (.int v))) => some (l,r,v)
  | _ => none

def fill (g : Obligation) : Option Obligation := do
  let [a,b,c] := g.binders.map (Term.var ∘ Var.name) | none
  let .bin .eq first (.node _ .list xs) :: _ := g.hyps | none
  guard (first == a)
  let initial ← parts xs
  let (lo,hi,assignedValue) ← g.hyps.findSome? assigned
  guard (initial.length == 3 && 0 ≤ lo && lo ≤ hi && hi == 3)
  let .bin .and (.bin .and p q) r := g.claim | none
  let initialAt := fun k => initial[(k : Nat)]?.getD (.int 0)
  let matchesAt := fun (k : Nat) t => match t with
    | Term.bin .eq (.get _ target (.int i)) v =>
        target == c && i == (k : Int) &&
          v == (if lo ≤ (k : Int) then .int assignedValue else initialAt k)
    | _ => false
  guard (matchesAt 0 p && matchesAt 1 q && matchesAt 2 r)
  let j := alias g
  let len := Term.len b
  let inside := fun (k : Nat) => decide (lo ≤ (k : Int))
  let present := fun (k : Nat) => Term.bin .lt (.int k) len
  let value := fun k => tie (j k) (.int assignedValue)
  let atSlot := fun k =>
    if inside k then value k else tie (j k) (initialAt k)
  let each := (List.range initial.length).map fun k =>
    Term.bin .imp (.bin .and (.prop true) (present k))
      (if inside k then .prop true else .bin .imp (.prop true) (atSlot k))
  let written := (List.range initial.length).filter inside |>.map value
  let hs := [tie (.len a) (.int initial.length)] ++ unsigned len 65535 ++
    [tie len (.int initial.length),tie c b] ++ each ++ written ++
    (List.range initial.length).map (fun k => Reads.defaultAt (present k) (Reads.fresh g + k))
  return bag g initial.length hs (.bin .and (.bin .and (atSlot 0) (atSlot 1)) (atSlot 2))

theorem freshElement {i : Nat} {v : Var} {g : Obligation} (mem : v ∈ g.binders) :
    v.id < Reads.fresh g + i := by
  have lt : v.id < Reads.fresh g := (Expansion.freshIndex g.binders 0).2 v mem
  omega

end Receipts.Subgoals

#print axioms Receipts.Subgoals.freshElement
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
