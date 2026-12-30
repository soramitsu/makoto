import HostMixedReceiptFillReads

/-! The output contract preserves the first byte of a short buffer
    and the extra byte after a full write. Rebuild the corresponding
    guards and default reads in first-use order. Mentioning the updated
    list by its length records its column without assuming the value
    or length of its elements. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open Ukehi

namespace Receipts.Subgoals
open NativeProof EvidenceReplay

def signed (x : Term) : List Term :=
  [.bin .le (.int (-9223372036854775808)) x,.bin .le x (.int 9223372036854775807)]

def result (status buf out temp localName left right : Term) (capacity : Int) : List Term :=
  let size := Term.len buf
  let z := Term.int 0
  let amount := Term.int 96
  let small := Term.bin .lt size amount
  let error := Term.bin .lt status z
  signed status ++ unsigned size 18446744073709551615 ++
  [tie size (.int capacity),
   .bin .or (.bin .and (.bin .le (.int (-4095)) status) error) (tie status amount),
   .bin .imp small error,
   .bin .imp (.bin .and (.bin .lt z size) small) (tie left (.int 7)),
   .bin .imp (.bin .gt size amount) (tie right (.int (if capacity > 96 then 7 else 0))),
   tie out buf,tie temp status,tie localName status] ++ signed status ++
   [if capacity > 96 then .bin .or error (tie status amount) else error]

def saved (g : Obligation) : Option Obligation := do
  let args := g.binders.map (Term.var ∘ Var.name)
  let [scalarBytesInput,positionVarInput,storedInput,domainInput,shortInput,statusInput,bufInput,writtenInput,tempInput,refusedInput] :=
    args.take 10 | none
  let restInput := args.drop 10
  let .bin .eq (.get _ target (.int slot)) (.int 7) := g.claim | none
  let n := Reads.fresh g
  let j := alias g
  let zeroed := tie scalarBytesInput (.fill 32 (.int 0))
  let before := tie shortInput (.fill 95 (.int 7))
  guard (zeroed ∈ g.hyps && before ∈ g.hyps)
  let base := [zeroed,tie positionVarInput (.int 0),tie (.len storedInput) (.len storedInput),
    tie (.len domainInput) (.int 43),before]
  let len := Term.len bufInput
  let guards := fun i =>
    [Reads.defaultAt (.bin .lt (.int 0) len) (n+i),
     Reads.defaultAt (.bin .lt (.int 96) len) (n+i+1)]
  let left := fun i => result statusInput bufInput writtenInput tempInput refusedInput (j i) (j (i+1)) 95
  if restInput.isEmpty then
    guard (target == writtenInput && slot == 0)
    return bag g 2 (base ++ left 0 ++ guards 0) (tie (j 0) (.int 7))
  let [startInput,rcInput,largeInput,afterInput,copyInput,okInput] := restInput | none
  guard (target == afterInput && slot == 96 && tie startInput (.fill 97 (.int 7)) ∈ g.hyps)
  let hs := base ++ left 1 ++ [tie (j 1) (.int 7),tie startInput (.fill 97 (.int 7))] ++
    result rcInput largeInput afterInput copyInput okInput (j 3) (j 0) 97 ++
    [Reads.defaultAt (.bin .lt (.int 96) (.len largeInput)) n] ++ guards 1 ++
    [Reads.defaultAt (.bin .lt (.int 0) (.len largeInput)) (n+3)]
  return bag g 4 hs (tie (j 0) (.int 7))

theorem retained [Meaning] {p : Schema.Program} {ρ : Valuation}
    {status buf out temp localName left right : Term} {capacity : Int}
    (facts : ∀ h ∈ result status buf out temp localName left right capacity, h.holds p ρ)
    (room : 96 < capacity) : right.val p ρ = .int 7 := by
  have size : (tie (.len buf) (.int capacity)).holds p ρ :=
    facts _ (by simp [result])
  have after : (Term.bin .imp (.bin .gt (.len buf) (.int 96))
      (tie right (.int (if capacity > 96 then 7 else 0)))).holds p ρ :=
    facts _ (by simp [result])
  simp only [tie,Term.holdsEq,Term.valInt] at size
  simp only [tie,Term.holdsImp,Term.holdsGt,size,Term.valInt,Image.numInt,if_pos room] at after
  exact after room

end Receipts.Subgoals

#print axioms Receipts.Subgoals.retained
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
