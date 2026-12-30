import HostMixedReceiptPrefixRows

/-! Contextual Echo examples. Keep the reads from both calls to shift,
    the fields and clamped choices of both counter updates, and the
    decimal result constrained by the original nonzero port condition. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.EchoPlan
open ContextPlan

def twoShifts (g : Obligation) : Obligation :=
  let v := Named.arg g
  let n := (v 1).len
  let m := (v 3).len
  let s := Named.symbol g
  let six := Term.int 6
  let line := [98,99,10,100].zipIdx.map fun (byte,k) => (s (k+1)).eq (.int byte)
  let copied := (s 0).eq (s 4)
  let fallbacks := (List.range 4).map fun k => defaultAt (.int (Int.ofNat k)) n (s (k+1))
  let hs := [(v 0).len.eq six,.prop true,.prop true] ++ Named.limited n ++
    [n.eq six,(v 2).len.eq n] ++ line ++ Named.limited m ++
    [m.eq n,(v 4).len.eq m,(Term.prop true).imp ((s 1).eq (.int 98)),
     (Term.prop true).imp copied,copied,defaultAt ContextPlan.zero m (s 0)] ++ fallbacks
  { g with binders := Named.extend g 5, hyps := hs, claim := (s 0).eq (.int 100) }

def record (received sent : Term) :=
  Named.limited received ++ Named.limited sent ++ [sent.le received,sent.le received]

def freshRecord (received sent copyR copyS choice : Term) (total : Int) :=
  record received sent ++
    [received.eq (.int total),sent.le received,sent.eq choice,copyR.eq received,copyS.eq sent]

def clamp (candidate limit actual : Term) :=
  let fits := candidate.le limit
  either (fits.and (actual.eq candidate)) (fits.not.and (actual.eq limit))

def counters (g : Obligation) : Obligation :=
  let fields : Obligation := {g with binders := []}
  let s := Named.symbol fields
  let first := (s 6).eq (.int 5)
  let second := (s 7).eq (.int 5)
  let hs := record (s 0) (s 1) ++ (List.range 6).map (fun i => (s i).eq ContextPlan.zero) ++
    List.replicate 5 (.prop true) ++ freshRecord (s 6) (s 7) (s 8) (s 9) (s 14) 5 ++
    [first,second] ++ freshRecord (s 10) (s 11) (s 12) (s 13) (s 15) (5+7) ++
    [clamp (.int 9) (s 6) (s 14),clamp (.int (5+2)) (s 10) (s 15)]
  { fields with
    binders := Named.extend fields 16, hyps := hs,
    claim := ((s 10).eq (.int 12)).and ((s 11).eq (.int 7)) }

def invalidPort (g : Obligation) : Obligation :=
  let result := Named.symbol g 0
  let legal := ((Term.prop true).and (ContextPlan.one.le result)).and (result.le (.int 65535))
  { g with binders := Named.extend g 1, hyps := [], claim := (legal.and (ContextPlan.zero.eq result)).not }

def calls (g : Obligation) : Option Obligation :=
  if g.claim = EchoPair.expect 4 0 100 then some (twoShifts g)
  else if g.claim = EchoStats.equal (EchoStats.pair 6) 12 7 then some (counters g)
  else if g.claim = (EchoExamples.clause [55,48,48,55] 0).not then some (invalidPort g)
  else none

/-- In either branch of a clamp, the result cannot exceed the amount
    received. This also covers a saturated received count. -/
theorem within {candidate limit actual : Int}
    (choice : (candidate ≤ limit ∧ actual = candidate) ∨ (¬ candidate ≤ limit ∧ actual = limit)) :
    actual ≤ limit := by
  omega

end Receipts.EchoPlan

#print axioms Receipts.EchoPlan.within
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
