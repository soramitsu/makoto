import DataEquationRules
import HostFlowDynamicRecursiveSearch

/-! Apply the equation checks to the general host generator. Keep
    the original ordinal of every remaining claim and all scheduler duties. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi

def settled (p : Schema.Program) (bound : Nat) : Claim → Bool
  | .obligation g => byEquation p bound g
  | .example t => conclude p bound t || agrees p bound t

def pending (p : Schema.Program) (bound : Nat) (t : Packet) :=
  (published t).zipIdx.filter fun pair => !settled p bound pair.1

def Remainder (p : Schema.Program) (bound : Nat) (t : Packet) :=
  ∀ m, Follows p m → ∀ item ∈ pending p bound t, @Claim.valid m p item.1

variable {p : Schema.Program} {bound : Nat} {g : Claim} {t : Packet} {i : Nat}

theorem justified [m : Meaning] (facts : Follows p m) (ok : settled p bound g = true) :
    g.valid p := by
  cases g with
  | obligation o => exact validEquation facts ok
  | «example» a =>
    rcases Bool.or_eq_true_iff.mp ok with closed | symbolic
    · exact fun ρ => concluded facts ρ closed
    · exact fun ρ => derived facts ρ symbolic

theorem position :
    (g,i) ∈ pending p bound t ↔ (published t)[i]? = some g ∧ settled p bound g = false := by
  simp [pending,List.mem_zipIdx_iff_getElem?]

theorem exactRemainder : Remainder p bound t ↔ Generated.AllGoals p t := by
  constructor
  · intro left m facts g occurs
    obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp occurs
    cases ok : settled p bound g with
    | false => exact left m facts _ (position.mpr ⟨index,ok⟩)
    | true => exact justified facts ok
  · intro all m facts item occurs
    obtain ⟨g,i⟩ := item
    exact all m facts g (List.mem_iff_getElem?.mpr ⟨i,(position.mp occurs).1⟩)

variable {bs : List UInt8} {u : Ranked.Plan} {depth : Nat} {ids : List Nat}

theorem released (accepted : Generated.Recursive.Search.check bs u depth = some (p,t,ids))
    (rest : Remainder p bound t) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
      ∀ drivers, Pending p ids drivers ↔ Coverage.Transcript.Obligations p drivers ∧
        Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨read,_,_,_,prove⟩ := Generated.Recursive.source
    (Generated.Recursive.Search.equivalent.mp accepted)
  exact ⟨read,prove (exactRemainder.mp rest)⟩

theorem finished (accepted : Generated.Recursive.Search.check bs u depth = some (p,t,[]))
    (ok : pending p bound t = []) : ∀ drivers, Coverage.Transcript.Certified bs p drivers := by
  have rest : Remainder p bound t := by intro _ _ _ mem; rw [ok] at mem; contradiction
  exact Generated.Recursive.Search.correct accepted (exactRemainder.mp rest)

#print axioms justified
#print axioms position
#print axioms exactRemainder
#print axioms released
#print axioms finished
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
