import HostMixedReceiptAliases
import HostMixedReceiptEcho
import HostEchoServeProof

/-! Focused arithmetic for the ledger transfer. Keep the two observed
    elements separate. The debit changes the source balance, leaving
    the destination unchanged under the original distinctness premise.
    Arithmetic replay supplements the decoded ledger proof. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Named
open NativeProof EvidenceReplay

def arg (g : Obligation) (i : Nat) : Term :=
  .var (((g.binders.find? fun v => v.id == i).map Var.name).getD (.free i .MathInt))

def next (g : Obligation) : Nat :=
  g.binders.foldl (fun j v => max j (v.id+1)) 0

def symbol (g : Obligation) (offset : Nat) : Term :=
  .var (.free (next g + offset) .MathInt)

def extend (g : Obligation) (n : Nat) : List Var :=
  g.binders ++ (List.range' (next g) n).map (fun i => ⟨i,.MathInt,.result⟩)

def limited (t : Term) : List Term := [(.int 0 : Term).le t,t.le (.int 18446744073709551615)]

def bounded (t : Term) : Term := t.range .U64

def credit (g : Obligation) : Obligation :=
  let v := arg g
  let size := (v 0).len
  let fromIndex := v 1
  let toIndex := v 2
  let amount := v 3
  let original := symbol g 0
  let other := symbol g 1
  let room := Term.bin .sub (.int 18446744073709551615) amount
  let debit := Term.bin .sub original amount
  let sum := Term.bin .add other amount
  let small := Term.test false (original.lt amount)
  let large := Term.test false (.bin .gt other room)
  let read := fun (i t : Term) => (i.lt size).imp (bounded t)
  let facts := [(fromIndex,original),(fromIndex,debit),(toIndex,other),(toIndex,other)]
  let sizeBounds := [(Term.int 0).le size,size.le (.int 65535)]
  let hs := sizeBounds ++ limited fromIndex ++ limited toIndex ++ limited amount ++
    [fromIndex.lt size,toIndex.lt size,fromIndex.ne toIndex,(v 4).eq fromIndex] ++
    limited fromIndex ++ [fromIndex.lt size,(v 5).eq original] ++ limited original ++
    [(v 6).eq small,small.eq .no,(v 7).eq toIndex] ++ limited toIndex ++
    [toIndex.lt size,(v 8).eq other] ++ limited other ++ [(v 9).eq room] ++ limited room ++
    [(v 10).eq large,large.eq .no,(v 11).len.eq size,(v 12).eq fromIndex] ++
    limited fromIndex ++ [fromIndex.lt size,(v 13).eq original] ++ limited original ++
    [(v 14).eq debit] ++ limited debit ++ [(v 15).len.eq size] ++ sizeBounds ++
    [(v 16).len.eq size,(v 17).eq toIndex] ++ limited toIndex ++
    [toIndex.lt size,(v 18).eq other] ++ limited other ++
    (facts.map fun (i,t) => ((Term.int 0).le i).imp (read i t)) ++
    (facts.map fun (i,t) => read i t)
  { g with binders := extend g 2, hyps := hs, claim := bounded sum }

def matrices (g : Obligation) (weights : List Weights) : Option (List Matrix) := do
  let h ← Order.ranked g
  let q ← Raw.Full.Goal.Cert.question id (fun _ => true) 32 h
  let (w,rows) ← MixedGoal.prepareSource q.decls q.claim q.premises 32 .disabled
    (Order.hints (h.binders.length+1) weights) 16384
  MixedReceipt.pack w rows

/-- The debit-side arithmetic leaves the independent destination
    credit safe precisely because the overflow branch was excluded. -/
theorem creditValid {balance amount : Int} (funds : 0 ≤ balance) (sent : 0 ≤ amount)
    (guarded : ¬balance > 18446744073709551615-amount) :
    0 ≤ balance+amount ∧ balance+amount ≤ 18446744073709551615 := by
  omega

#print axioms creditValid
end Receipts.Named
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
