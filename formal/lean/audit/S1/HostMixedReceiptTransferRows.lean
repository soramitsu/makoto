import HostMixedReceiptPrefixRows

/-! Ledger transfer paths. The guarded debit and credit refer to
    separate reads of the initial ledger. Reconstruct both update
    equations, the middle total and the post-update read choice.
    The original list and sum obligations retain their own proofs. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.ContextPlan
open HostReserve.VC.Package

def listBounds (n : Term) := [zero.le n,n.le (.int 65535)]
def largest := Term.int 18446744073709551615

def guards (g : Obligation) (original other : Term) : List Term :=
  let v := Named.arg g
  let n := (v 0).len
  let i := v 1
  let j := v 2
  let a := v 3
  let room := minus largest a
  let small := Term.test false (original.lt a)
  let large := Term.test false (.bin .gt other room)
  listBounds n ++ Named.limited i ++ Named.limited j ++ Named.limited a ++
    [i.lt n,j.lt n,i.ne j,(v 4).eq i] ++ Named.limited i ++
    [i.lt n,(v 5).eq original] ++ Named.limited original ++
    [(v 6).eq small,small.eq .no,(v 7).eq j] ++ Named.limited j ++
    [j.lt n,(v 8).eq other] ++ Named.limited other ++ [(v 9).eq room] ++ Named.limited room ++
    [(v 10).eq large,large.eq .no,(v 11).len.eq n,(v 12).eq i] ++
    Named.limited i ++ [i.lt n,(v 13).eq original] ++ Named.limited original

def consistentAt (idx t : Term) (known : List (Term × Term)) : List Term :=
  known.map fun (i,a) => (idx.eq i).imp (t.eq a)

def debit (g : Obligation) : Obligation :=
  let v := Named.arg g
  let n := (v 0).len
  let a := v 3
  let sym := Named.symbol g
  let original := sym 0
  let other := sym 1
  let first := sym 2
  let next := sym 3
  let sent := sym 4
  let final := sym 5
  let fromTo := [(v 1,original),(v 2,other)]
  let hs := guards g original other ++
    [firstFact n first,(zero.le original).imp (indexFact original n next),
     (zero.le a).imp (indexFact a n sent),(Term.prop true).imp (indexFact largest n final),
     indexFact original n next,indexFact a n sent] ++
    consistentAt zero first fromTo ++ [defaultAt zero n first] ++
    consistentAt original next (fromTo ++ [(zero,first)]) ++
    [either (inside original n) (next.eq zero)] ++
    consistentAt a sent (fromTo ++ [(zero,first),(original,next)]) ++ [defaultAt a n sent] ++
    consistentAt largest final (fromTo ++ [(original,next),(a,sent)]) ++ [defaultAt largest n final]
  { g with binders := Named.extend g 6, hyps := hs, claim := Named.bounded (minus original a) }

def conserved (g : Obligation) : Obligation :=
  let v := Named.arg g
  let n := (v 0).len
  let i := v 1
  let j := v 2
  let a := v 3
  let s := Named.symbol g
  let original := s 5
  let other := s 6
  let read := s 7
  let reduced := minus original a
  let raised := plus other a
  let left := sumEquation (s 1) (s 0) original reduced
  let right := sumEquation (s 3) (s 2) other read
  let lhs := (Named.bounded reduced).and (inside i n)
  let rhs := fun value => (Named.bounded value).and (inside j n)
  let hs := guards g original other ++ [(v 14).eq reduced] ++ Named.limited reduced ++
    [(v 15).len.eq n] ++ listBounds n ++ [(v 16).len.eq n,(v 17).eq j] ++ Named.limited j ++
    [j.lt n,(v 18).eq other] ++ Named.limited other ++ [(v 19).eq raised] ++ Named.limited raised ++
    [(v 20).len.eq n] ++ listBounds n ++
    [left,right,lhs.imp left,lhs.imp (sumEquation (s 1) (s 3) original reduced),
     (rhs read).imp right,(rhs raised).imp (sumEquation (s 3) (s 4) other raised),
     either ((j.lt n).and (read.eq raised)) ((j.lt n).not.and (read.eq other))]
  { g with binders := Named.extend g 8, hyps := hs, claim := (s 4).eq (s 1) }

def preservedSlot (g : Obligation) : Obligation :=
  let v := Named.arg g
  let n := (v 2).len
  let ok := (v 1).eq .yes
  let s := Named.symbol g
  let target := (s 1).eq (.int 7)
  let first := (s 2).eq zero
  let second := (s 3).eq (.int 11)
  let three := Term.int 3
  let hs := [(v 0).len.eq three,.prop true,.prop true] ++ listBounds n ++
    [n.eq three,ok.imp first,ok.imp second,ok.not.imp (n.eq three),.bin .iff ok (.prop true),
     (s 0).eq (.int 18),(v 3).len.eq n,(v 4).eq (v 1),(v 5).eq (v 1),ok,
     ((Term.prop true).and ((Term.int 2).lt n)).imp ((Term.prop true).imp target),
     first,second,defaultAt (.int 2) n (s 1),defaultAt zero n (s 2),defaultAt one n (s 3)]
  { g with binders := Named.extend g 4, hyps := hs, claim := target }

def transfer (g : Obligation) : Option Obligation :=
  if Ledger.debitSafe.check g then some (debit g)
  else if Ledger.success.check g && decide
      (g.claim = (Ledger.total (Ledger.a 20)).eq (Ledger.total (Ledger.a 0))) then
    some (conserved g)
  else if Ledger.preserved.check g && decide
      (g.claim = (Ledger.get (Ledger.after 3) (.int 2)).eq (.int 7)) then
    some (preservedSlot g)
  else none

theorem transferValid [m : Meaning] {p : Schema.Program} {g h : Obligation}
    (eqs : Raw.Full.Goal.Follows p m) (seen : Ledger.recognized p = true)
    (made : transfer g = some h) : g.Valid p := by
  unfold transfer at made
  split at made
  · exact Ledger.Group.sound ‹_› Ledger.debitValid
  split at made
  · exact Ledger.Group.sound ((Bool.and_eq_true _ _).mp ‹_›).1 (Ledger.successValid eqs seen)
  split at made
  · exact Ledger.Group.sound ((Bool.and_eq_true _ _).mp ‹_›).1 Ledger.unchangedThird
  contradiction

end Receipts.ContextPlan

#print axioms Receipts.ContextPlan.transferValid
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
