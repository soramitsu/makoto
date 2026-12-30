import HostMixedReceiptCredit
import HostMixedReceiptService

/-! Signed truncation introduces a quotient, a remainder and their
    associated product. Track the two absolute-value choices separately.
    For an Option return retain each observed tag and its guarded payload.
    All three projections require the corresponding original rule. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.ContextPlan
open HostReserve.VC.Package

def either (a b : Term) := Term.bin .or a b

def signed (a : Term) : List Term :=
  [(.int (-2147483648) : Term).le a,a.le (.int 2147483647)]

def division (x y q r product : Term) : List Term :=
  let zero := Term.int 0
  [x.eq (.bin .add product r),
   (zero.lt y).imp ((y.neg.lt r).and (r.lt y)),
   (y.lt zero).imp ((y.lt r).and (r.lt y.neg)),
   (zero.le x).imp (zero.le r),(x.le zero).imp (r.le zero),
   (y.eq zero).imp ((q.eq zero).and (product.eq zero))]

def absolute (t choice : Term) : Term :=
  let negative := t.lt (.int 0)
  either (negative.and (choice.eq t.neg)) (negative.not.and (choice.eq t))

def truncation (g : Obligation) (magnitude : Bool) : Obligation :=
  let x := Named.arg g 0
  let y := Named.arg g 1
  let q := Named.symbol g 0
  let r := Named.symbol g 1
  let prod := Named.symbol g 2
  let zero := Term.int 0
  let forward := Term.bin .ge x zero
  let hs := signed x ++ signed y ++
    [y.ne zero,either forward forward.not,forward.imp (q.eq q),forward.not.imp (q.eq q.neg.neg)] ++
    division x y q r prod
  if magnitude then
    let a := Named.symbol g 3
    let b := Named.symbol g 4
    { g with binders := Named.extend g 5, hyps := hs ++ [absolute r a,absolute y b], claim := a.lt b }
  else
    { g with
      binders := Named.extend g 3, hyps := hs,
      claim := either (r.eq zero) (.bin .iff (r.lt zero) (x.lt zero)) }

/-- Replace the three Option binders by tag/payload pairs, in order of
    definition. The truncation variables follow them. -/
def returned (g : Obligation) : Obligation :=
  let v := Named.arg g
  let x := v 0
  let y := v 1
  let cols := [Schema.Ty.Bool,.MathInt,.Bool,.MathInt,.Bool,.MathInt,.MathInt,.MathInt,.MathInt]
  let extra : List Var := cols.zipIdx.map fun (t,j) => ⟨Named.next g+j,t,.result⟩
  let tag := fun j => Term.var (.free (Named.next g+j) .Bool)
  let int := Named.symbol g
  let present := (tag 0).eq .yes
  let kept := (tag 2).eq .yes
  let result := (tag 4).eq .yes
  let q := int 6
  let r := int 7
  let prod := int 8
  let zero := Term.int 0
  let badX := x.eq (.int (-2147483648))
  let badY := y.eq (.int (-1))
  let defined := (y.ne zero).and (badX.and badY).not
  let test := Term.test false (y.eq zero)
  let unset := test.eq .yes
  let nonzero := test.eq .no
  let minimum := (v 4).eq .yes
  let ordinary := (v 4).eq .no
  let reject := (v 10).eq .yes
  let allow := (v 10).eq .no
  let hs := signed x ++ signed y ++
    [(v 2).eq test,either unset nonzero,unset.imp ((v 3).eq .yes),
     nonzero.imp ((v 4).eq (.test false badX)),nonzero.imp (either minimum ordinary),
     nonzero.imp (minimum.imp ((v 5).eq (.test false badY))),
     nonzero.imp (minimum.imp ((v 6).eq (v 5))),nonzero.imp (ordinary.imp ((v 7).eq .no)),
     nonzero.imp (minimum.imp ((v 8).eq (v 6))),nonzero.imp (ordinary.imp ((v 8).eq (v 7))),
     nonzero.imp ((v 9).eq (v 8)),unset.imp ((v 10).eq (v 3)),nonzero.imp ((v 10).eq (v 9)),
     either reject allow,reject.imp present.not,reject.imp (present.imp ((int 1).range .I32)),
     allow.imp ((v 12).eq r),allow.imp ((v 12).range .I32),
     allow.imp (kept.and ((int 3).eq (v 12))),allow.imp (kept.imp ((int 3).range .I32)),
     reject.imp (((tag 4).eq (tag 0)).and (result.imp ((int 5).eq (int 1)))),
     allow.imp (((tag 4).eq (tag 2)).and (result.imp ((int 5).eq (int 3))))] ++
    division x y q r prod
  { g with
    binders := g.binders.filter (fun b => decide (b.ty ≠ DivRem.opt)) ++ extra,
    hyps := hs, claim := (result.imp (defined.and ((int 5).eq r))).and (result.not.imp defined.not) }

def remainder (g : Obligation) : Option Obligation :=
  if DivRem.smaller.matches g then some (truncation g true)
  else if DivRem.sign.matches g then some (truncation g false)
  else if DivRem.postR.matches g then some (returned g)
  else none

theorem remainderValid [m : Meaning] {p : Schema.Program} {g h : Obligation}
    (eqs : Raw.Full.Goal.Follows p m) (seen : DivRem.recognized p = true)
    (made : remainder g = some h) : g.Valid p := by
  have law := DivRem.equations eqs seen
  unfold remainder at made
  split at made
  · exact DivRem.Rule.sound (DivRem.lemmasValid law DivRem.smaller (by simp [DivRem.identities])) ‹_›
  split at made
  · exact DivRem.Rule.sound (DivRem.lemmasValid law DivRem.sign (by simp [DivRem.identities])) ‹_›
  split at made
  · exact DivRem.Rule.sound (DivRem.known law DivRem.postR (by simp [DivRem.rules])) ‹_›
  contradiction

end Receipts.ContextPlan

#print axioms Receipts.ContextPlan.remainderValid
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
