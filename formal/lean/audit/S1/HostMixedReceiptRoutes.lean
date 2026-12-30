import HostMixedReceiptGrounded
import HostEchoServeProof

/-! Recover singleton leaves from the regenerated obligations. The
    buffer and service rules use only the matched premises. Parser and
    sequence rows compare the binders, hypotheses and original claim,
    with the parser equations interpreted under the decoded program.
    The last rejected port has one integer-relations component. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Misc
open NativeProof EvidenceReplay

def admitted (p : Schema.Program) (g : Obligation) : Bool :=
  WindowRows.accepts WindowRows.prefixLayout g || EchoServeRows.accepts g ||
    EchoSelection.supports p g

theorem valid [m : Meaning] {p : Schema.Program} {g : Obligation}
    (eqs : Raw.Full.Goal.Follows p m) (ok : admitted p g = true) : g.Valid p := by
  simp only [admitted,Bool.or_eq_true] at ok
  rcases ok with (out | serve) | echo
  · exact WindowRows.valid out
  · exact EchoServeRows.valid serve
  exact EchoSelection.sound eqs echo

/-- The two grounded boundary conjunctions retain respectively 24
    and 30 zero-coefficient columns after evaluation. Use the site
    and the number of generated binders to distinguish the layouts. -/
def singleton (g : Obligation) : Option (EvidenceSource.Selector × Nat) := do
  let r := EchoRows.row g
  match g.site, g.cls with
  | some 1, .postcondition =>
    let x := WindowRows.prefixLayout
    guard (WindowRows.applies g (WindowRows.negative x) ||
      WindowRows.applies g (WindowRows.firstByte x))
    return (.integerRelations,0)
  | some 3, .invariantPreserved =>
    guard (WindowRows.applies g EchoServeRows.outerPreserved)
    return (.sliced,0)
  | some 14, .postcondition =>
    guard (r = EchoRows.Shift.row26)
    return (.sliced,0)
  | some 15, .invariantEntry =>
    guard (r = EchoRows.row5)
    return (.grounded,0)
  | some 30, .assertion =>
    guard (r = EchoRows.row31)
    return (.sliced,0)
  | some 31, .assertion =>
    guard (g.binders.length == 42 && EchoPortLiteral.inferred g)
    return (.grounded,24)
  | some 32, .postcondition =>
    guard (r = EchoRows.row32)
    return (.integerRelations,0)
  | some 42, .assertion =>
    guard (g.binders.length == 57 && EchoPortLiteral.inferred g)
    return (.grounded,30)
  | some 45, .postcondition =>
    guard (r = EchoRows.row37)
    return (.components,0)
  | _, _ => none

abbrev Shape := EvidenceSource.Selector × Nat

def constant (n : Nat) : Matrix := [(-1) :: List.replicate n 0]

def route : Regenerate Shape where
  leaf := fun tag (wanted,n) =>
    if tag = wanted then some [constant n] else none
  components := fun tag (wanted,n) =>
    if tag = .components ∧ wanted = .components then some [(.integerRelations,n)] else none
  tree := fun _ _ _ => none
  pruned := fun _ _ => none

theorem selected {s : Shape} {c : Cert} {ms : List Matrix}
    (ok : regen route s c = some ms) :
    c.translation = s.1 ∧ ms = [constant s.2] ∧
      (c.translation = .components → c.parts = [.integerRelations]) := by
  obtain ⟨tag,n⟩ := s
  cases which : EvidenceSource.kind c.translation with
  | components =>
    obtain ⟨goals,parts,splitAt,count,leaves,shape⟩ :=
      component_plan route (tag,n) c ms which ok
    simp only [route] at splitAt
    split at splitAt
    · rename_i yesWant
      obtain ⟨yes,want⟩ := yesWant
      cases splitAt
      simp only [List.length_cons,List.length_nil] at count
      obtain ⟨leaf,part⟩ := List.length_eq_one_iff.mp count.symm
      rw [part] at leaves
      simp only [route,List.zip_cons_cons,List.zip_nil_right,List.mapM_cons,List.mapM_nil,
        Option.bind_eq_bind,Option.bind_eq_some_iff] at leaves
      obtain ⟨xs,check,ys,empty,eq⟩ := leaves
      split at check
      · rename_i label
        cases check
        cases empty
        cases eq
        exact ⟨yes.trans want.symm,by simpa using shape,fun _ => by rw [part,label]⟩
      contradiction
    contradiction
  | leaf =>
    simp only [regen,which,route,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,_,_,test⟩ := ok
    split at test
    · rename_i yes
      exact ⟨yes,(Option.some.inj test).symm,fun eq => by
        rw [eq] at which
        contradiction⟩
    contradiction
  | tree | pruned =>
    simp only [regen,which,route,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,_,_,bad⟩ := ok
    cases bad

def replay (p : Schema.Program) (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  let q := dutyOf g
  (singleton q).any fun s => admitted p q && (EvidenceRead.read raw).any fun c =>
    decide (EvidenceReplay.accept EvidenceRead.read EvidenceWire.canonical route
      Consequences.kernel c.toExpected s raw = some ())

theorem replayed {p : Schema.Program} {raw : Bytes} {g : Ukehi.Claim}
    (ok : replay p raw g = true) :
    admitted p (dutyOf g) = true ∧ ∃ s c ms,
      singleton (dutyOf g) = some s ∧
      Accepted EvidenceRead.read EvidenceWire.canonical route Consequences.kernel
        c.toExpected s raw c ms := by
  simp only [replay,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨s,shape,admit,c,read,pass⟩ := ok
  obtain ⟨r,ms,success,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ pass
  have eq : c = r := Option.some.inj (read.symm.trans success.decoded)
  subst r
  exact ⟨admit,s,c,ms,shape,success⟩

def singles : Modeled where
  check := replay
  sound := by
    intro p raw g ok m eqs
    letI : Meaning := m
    exact asDuty.mp (valid eqs (replayed ok).1)

end Receipts.Misc

#print axioms Receipts.Misc.valid
#print axioms Receipts.Misc.selected
#print axioms Receipts.Misc.replayed
#print axioms Receipts.Misc.singles
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
