import DataCarrierLists
import HostTypedMeaningPacket

/-! Move from the ordinary proof to actual list carriers for every
    model. Sequence declarations need the separate checked declaration rule. -/
namespace Makoto.S1.Raw.Full.Goal.Carriers.Live
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi

open WindowsMeaning

variable {p : Schema.Program} {m : Meaning} {t : Packet} {r : WindowsMeaning.Table}
    {g : Obligation} {bs : List UInt8}

theorem admitted (ok : Bounded.question p r g = true) :
    (Bounded.ordinary g || Bounded.restored p g) = true := by
  cases r with
  | acyclic => exact Bool.or_eq_true_iff.mpr (.inl ok)
  | total => exact Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mp ok).1)
  | sum | service =>
    simp only [Bounded.question,Bounded.covers,Bool.and_eq_true] at ok
    exact ok.1.1

theorem model (law : Follows p m) (ok : Bounded.question p r g = true)
    (proof : @Obligation.Valid m p g) : Carriers.Valid m p g :=
  fun ρ fit => Bounded.source proof (admitted ok) law ρ (Bounded.admits.mpr fit)

theorem completeIff (ok : Bounded.check bs = some (p,t,r)) :
    Complete p t ↔ Generated.AllGoals p t := by
  obtain ⟨_,_,_,each,laws⟩ := Bounded.inspected ok
  refine ⟨publicGoals,?_⟩
  intro facts M follow c mem
  have original : @Claim.valid M p c := by
    rcases List.mem_append.mp mem with pub | call
    · exact facts M follow c pub
    obtain ⟨x,hit,rfl⟩ := List.mem_map.mp call
    exact Laws.valid (m := M) follow (laws x hit)
  cases c with
  | «example» a => exact original
  | obligation x => exact model (r := r) (g := x) follow (each _ mem) original

theorem allLists (complete : Complete p t) (hit : Claim.obligation g ∈ rows t)
    (law : Follows p m) {ρ : Valuation} (fit : Admits p g.binders ρ)
    {f : Name → List Image} (typed : Types p g.binders f)
    (hs : ∀ a ∈ g.hyps, @Term.holds m p a (replaceLists ρ f)) :
    @Term.holds m p g.claim (replaceLists ρ f) :=
  complete m law (.obligation g) hit _ (together fit typed) hs

#print axioms admitted
#print axioms model
#print axioms completeIff
#print axioms allLists
end Makoto.S1.Raw.Full.Goal.Carriers.Live
