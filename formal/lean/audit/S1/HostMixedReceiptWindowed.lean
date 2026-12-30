import HostMixedReceiptReadFacts

/-! The precondition and overflow checks share the frame result,
    signed send status, slice length and delimiter. On the shift
    branch, also instantiate the contract at each observed index. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Named

def sliceVar (g : Obligation) : Var := ⟨next g,.Slice .MathInt,.result⟩

def window (g : Obligation) (shift : Bool) : Obligation :=
  let v := arg g
  let len := (v 29).len
  let used := v 30
  let put := v 31
  let frame := v 36
  let sent := v 43
  let size := (v 53).len
  let rest := sub used frame
  let slice := (Term.var (sliceVar g).name).len
  let amount := symbol g 1
  let result := symbol g 2
  let delimiter := symbol g 3
  let last := sub frame one
  let offset := add zero last
  let prior := symbol g 4
  let checkEnd := Term.test false (frame.eq high)
  let finished := Term.test false (sent.lt frame)
  let range := (Term.prop true).and ((low used).and (used.le len))
  let inside := (low last).and (last.lt (sub used zero))
  let h := [len.eq limit] ++ limited used ++ [(Term.test false (.bin .gt used zero)).eq .yes] ++
    limited used ++ [low used,used.le len] ++ limited frame ++
    [.bin .or (frame.eq high) ((frame.le slice).and (frame.le limit)),
      (frame.eq zero).imp (slice.lt limit),(frame.eq high).imp (limit.le slice),
      ((zero.lt frame).and (frame.lt high)).imp (delimiter.eq (.int 10))] ++
    limited frame ++ [guardNot (frame.eq zero)] ++
    (if shift then [(v 40).eq checkEnd] else []) ++ [checkEnd.eq .no] ++
    (if shift then [] else limited sent ++ limited amount ++ signed result) ++
    rights frame sent amount result ++ limited sent ++ limited sent ++
    (if shift then [] else [(add put sent).le high]) ++
    [(v 51).eq finished,finished.eq .no] ++
    (if shift then limited size ++ [size.eq len,(v 54).len.eq size] else []) ++
    [range.imp (slice.eq (sub used zero)),range.imp (inside.imp (delimiter.eq prior))]
  let load := fun (i : Term) (off : Nat) =>
    let original := symbol g off
    let part := symbol g (off+1)
    let moved := symbol g (off+2)
    let fromIndex := symbol g (off+3)
    let lo := if i = zero ∨ i = high then Term.prop true else low i
    let hi := if i = zero then Term.prop true else i.lt limit
    let notEarlier := if i = zero then one.lt frame else (add i one).lt frame
    let priorGuard := hi.and (.bin .or (frame.eq zero) notEarlier)
    let bounds := hi.imp (byte original)
    let movedBounds := (i.lt size).imp (byte moved)
    let noDelimiter := (lo.and (i.lt slice)).imp
      (if i = high then .prop true else priorGuard.imp (part.ne (.int 10)))
    let transferred := (lo.and (i.lt rest)).imp (moved.eq fromIndex)
    let windows := if i = high then [] else [Read.mk len i original true,Read.mk slice i part true]
    let after := if shift then [Read.mk size i moved true,Read.mk len (add i frame) fromIndex false] else []
    ((if i = high then [Term.prop true] else [lo.imp bounds]) ++ [noDelimiter] ++
       (if shift then [lo.imp movedBounds,transferred] else []),
     (if i = high then [] else [bounds]) ++ (if shift then [movedBounds] else []),
     windows ++ after)
  let cells := if shift then [load zero 5,load used 9,load frame 13,load high 17]
    else [load frame 5,load used 7]
  let first := [Read.mk slice last delimiter false,Read.mk len offset prior false]
  { g with
    binders := g.binders ++ [sliceVar g] ++
      (List.range' (next g + 1) (if shift then 20 else 8)).map (fun i => ⟨i,.MathInt,.result⟩)
    hyps := h ++ cells.flatMap Prod.fst ++ (cells.flatMap fun c => c.2.1) ++
      readings (first ++ cells.flatMap fun c => c.2.2)
    claim := if shift then bounded rest else (frame.le used).and (used.le len) }

/-- An ordinary frame status is bounded by the length of the offered
    window. Both the shift precondition and the unsigned subtraction
    then hold without requiring a positive frame length. -/
theorem windowSafety {size used frame offered : Int}
    (available : used ≤ size) (room : used ≤ 18446744073709551615)
    (bound : 0 ≤ frame) (limit : frame = 18446744073709551615 ∨
      (frame ≤ offered ∧ frame ≤ 4096))
    (active : frame ≠ 18446744073709551615) (slice : offered = used-0) :
    (frame ≤ used ∧ used ≤ size) ∧ (0 ≤ used-frame ∧ used-frame ≤ 18446744073709551615) := by
  omega

#print axioms windowSafety
end Receipts.Named
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
