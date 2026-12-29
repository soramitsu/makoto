import HostMixedPrintedPositions
import HostMixedPrintedObserver
import HostMixedPrintedRelease

/-! Two canonical inputs. The Core program is the source of truth.
    The observer file supplies ordered labels, text and digest strings,
    and cannot grant a successful proof to a rejected program. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

def pair (bs observer : List UInt8) (r : Transcript.Route) :
    Option (Document × Schema.Program × Packet × List Ukehi.Line) := do
  let doc ← decode observer
  let result ← verify bs r doc.inventory doc.printed
  return (doc,result)

variable {bs observer : List UInt8} {r : Transcript.Route}
    {d : Document} {p : Schema.Program} {t : Packet} {ls : List Ukehi.Line}

theorem paired : pair bs observer r = some (d,p,t,ls) ↔ decode observer = some d ∧
    verify bs r d.inventory d.printed = some (p,t,ls) := by
  simp only [pair,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,first,_,second,rfl,rfl⟩
    exact ⟨first,second⟩
  exact fun ⟨first,second⟩ => ⟨d,first,_,second,rfl,rfl⟩

theorem certified (ok : pair bs observer r = some (d,p,t,ls)) :
    (∀ other, Represents observer other ↔ other = d) ∧
    Evidence bs r p t d.inventory ls d.printed := by
  obtain ⟨read,checked⟩ := paired.mp ok
  exact ⟨canonical read,certify checked⟩

theorem fromBytes (ok : pair bs observer r = some (d,p,t,ls))
    {i : Nat} {q : Observed} (pos : d.goals[i]? = some q) :
    ∃ g, (published t)[i]? = some g ∧ ls[i]? = some (q.key,g) ∧
      lookup ls q.key.id = [(q.key,g)] ∧ render p (q.key,g) = some q.text ∧
      (∃ m, Raw.Full.Goal.Follows p m ∧ @Ukehi.Claim.valid m p g) ∧
      ∀ m, Raw.Full.Goal.Follows p m → @Ukehi.Claim.valid m p g := by
  obtain ⟨key,text⟩ := observedAt pos
  obtain ⟨g,_,term,line,only,printed,good,model,all⟩ := perKey (paired.mp ok).2 key
  cases Option.some.inj (printed.symm.trans text)
  exact ⟨g,term,line,only,good,model,all⟩

#print axioms paired
#print axioms certified
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
