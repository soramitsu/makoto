import HostMixedReceiptCredit

/-! Generate element variables in observation order. Reuse a read
    only under equality of both its sequence and index. Out-of-bounds
    reads default to zero. The moved suffix, original buffer and frame
    window retain distinct length variables. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Named

abbrev low (x : Term) := (Term.int 0).le x
abbrev high := Term.int 18446744073709551615
abbrev limit := Term.int 4096
abbrev add (x y : Term) := Term.bin .add x y
abbrev sub (x y : Term) := Term.bin .sub x y
abbrev zero := Term.int 0
abbrev one := Term.int 1

structure Read where
  size : Term
  index : Term
  result : Term
  nonnegative : Bool

def different : Term → Term → Bool
  | .int m,.int n => decide (m ≠ n)
  | _,_ => false

def Read.premises (seen : List Read) (r : Read) : List Term :=
  let earlier := seen.filter fun t => decide (r.size = t.size) && !different r.index t.index
  let same := earlier.map fun t => (r.index.eq t.index).imp (r.result.eq t.result)
  let lt := r.index.lt r.size
  let valid := if r.nonnegative then lt else (low r.index).and lt
  same ++ [.bin .or valid (r.result.eq zero)]

def readings (xs : List Read) : List Term :=
  xs.zipIdx.flatMap fun (x,i) => x.premises (xs.take i)

def rights (frame sent amount result : Term) : List Term :=
  let positive := Term.bin .gt frame zero
  [sent.le frame,
   (frame.eq zero).imp ((amount.eq zero).and (result.eq zero)),
   positive.imp (.bin .gt amount zero),
   (sent.lt frame).imp ((((Term.int (-4095)).le result).and (result.le zero)).and
     (amount.le (add sent one))),
   ((sent.eq frame).and positive).imp (((Term.bin .gt result zero).and (result.le sent)).and
     (amount.le sent))]

def signed (x : Term) : List Term := [(.int (-9223372036854775808) : Term).le x,
  x.le (.int 9223372036854775807)]

def guardNot (t : Term) : Term := (Term.test false t).eq .no

def byte (t : Term) : Term := t.range .U8

def progress (g : Obligation) : Obligation :=
  let v := arg g
  let len := (v 29).len
  let used := v 30
  let put := v 31
  let frame := v 36
  let sent := v 43
  let amount := symbol g 0
  let result := symbol g 1
  let size := (v 53).len
  let total := add put sent
  let rest := sub used frame
  let test := Term.test false (sent.lt frame)
  let h := [(add put used).le limit,used.le len,guardNot (frame.eq zero),guardNot (frame.eq high)] ++
    signed result ++ rights frame sent amount result ++ limited sent ++ limited sent ++
    [(v 49).eq total] ++ limited total ++ [(v 50).eq total] ++ limited total ++
    [(v 51).eq test,test.eq .no] ++ limited size ++ [size.eq len,(v 55).eq rest] ++
    limited rest ++ [(v 56).eq rest] ++ limited rest ++ [(add total rest).le limit]
  let read := fun (i off : Nat) =>
    let x := [zero,used,frame][i]?.getD zero
    let source := symbol g off
    let target := symbol g (off+1)
    let lower := if i = 0 then Term.prop true else low x
    ([(lower.imp ((x.lt size).imp (byte source))),
      (lower.and (x.lt rest)).imp (source.eq target)],
     [Read.mk size x source (i == 0),Read.mk len (add x frame) target false])
  let entries := [read 0 2,read 1 4,read 2 6]
  { g with
    binders := extend g 8
    hyps := h ++ entries.flatMap Prod.fst ++ readings (entries.flatMap Prod.snd)
    claim := (low used).and (rest.lt used) }

/-- The reported send count bounds the frame from below, and the
    excluded zero status makes the loop rank strictly smaller. -/
theorem strictProgress {used frame sent : Int}
    (sentOk : 0 ≤ sent) (within : sent ≤ frame) (active : frame ≠ 0)
    (remaining : 0 ≤ used-frame) : 0 ≤ used ∧ used-frame < used := by
  omega

#print axioms strictProgress
end Receipts.Named
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
