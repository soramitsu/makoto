import HostMixedReceiptWindowed

/-! Select a projection only with its original semantic proof.
    Prepared windows and unprepared progress, digit and balance checks
    are distinct. Canonical bytes must carry the matching selection,
    and every weight must pass in the original branch order. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Named
open NativeProof EvidenceReplay HostReserve.VC.Package

def digit : Term → Bool
  | .bin .and (.bin .le (.int 48) (.get ty a i)) (.bin .le right (.int 57)) =>
    decide (right = .get ty a i)
  | _ => false

def allows (p : Schema.Program) (g : Obligation) : Bool :=
  Ledger.creditSafe.check g || EchoServeRows.accepts g || (digit g.claim && Grounded.echo p g)

theorem valid [m : Meaning] {p : Schema.Program} {g : Obligation}
    (eqs : Raw.Full.Goal.Follows p m) (yes : allows p g = true) : g.Valid p := by
  simp only [allows,Bool.or_eq_true,Bool.and_eq_true] at yes
  rcases yes with (ledger | serve) | ⟨_,parse⟩
  · exact Ledger.Group.sound ledger Ledger.creditValid
  · exact EchoServeRows.valid serve
  exact Grounded.echoChecked eqs parse

def select (g : Obligation) (prepared : Bool) (ws : List Weights) : Option (List Matrix) := do
  if prepared then
    if WindowRows.applies g EchoServeRows.shift then matrices (window g false) ws
    else if WindowRows.applies g EchoServeRows.remaining then matrices (window g true) ws
    else none
  else if Ledger.creditSafe.check g then matrices (credit g) ws
  else if WindowRows.applies g EchoServeRows.innerRank then matrices (progress g) ws
  else if digit g.claim then
    -- Retain the digit, the recursive value and its specialized result.
    some [[(-1) :: List.replicate (g.binders.length+3) 0]]
  else none

def route : Regenerate (Option (List Matrix)) where
  leaf := fun tag ms => if tag = .focused then ms else none
  tree := fun _ _ _ => none
  components := fun _ _ => none
  pruned := fun _ _ => none

def replay (p : Schema.Program) (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  (EvidenceRead.read raw).any fun c =>
    decide (c.translation = .focused) && allows p (dutyOf g) &&
      decide (EvidenceReplay.accept EvidenceRead.read EvidenceWire.canonical route
        Consequences.kernel c.toExpected (select (dutyOf g) c.prepared c.weights) raw = some ())

theorem checkedBytes {p : Schema.Program} {raw : Bytes} {g : Ukehi.Claim}
    (ok : replay p raw g = true) :
    allows p (dutyOf g) = true ∧ ∃ c ms, c.translation = .focused ∧
      select (dutyOf g) c.prepared c.weights = some ms ∧
      Accepted EvidenceRead.read EvidenceWire.canonical route Consequences.kernel c.toExpected
        (some ms) raw c ms := by
  simp only [replay,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨c,read,⟨tag,yes⟩,pass⟩ := ok
  obtain ⟨r,ms,success,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ pass
  have eq : c = r := Option.some.inj (read.symm.trans success.decoded)
  subst r
  have regenOk := success.regenerated
  simp only [regen,tag,EvidenceSource.kind,route,if_true,Option.bind_eq_bind,Option.bind_eq_some_iff] at regenOk
  obtain ⟨_,_,_,_,_,_,made⟩ := regenOk
  exact ⟨yes,c,ms,tag,made,by rw [made] at success; exact success⟩

def joined : Modeled where
  check := replay
  sound := by
    intro p raw g ok m eqs
    letI : Meaning := m
    exact asDuty.mp (valid eqs (checkedBytes ok).1)

end Receipts.Named

#print axioms Receipts.Named.checkedBytes
#print axioms Receipts.Named.valid
#print axioms Receipts.Named.joined
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
