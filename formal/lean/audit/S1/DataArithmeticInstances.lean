import DataArithmeticReadAlias
import DataLemmaLaw
import DataLemmaSum

/-! Discharge local call laws against Core definitions and the generated
    hypotheses. Keep public claims and local instances at their original positions. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Instances
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open Carriers.Live

/-- Match complete equations for paired quotient/remainder, repeated
    exclusive-or, and sum after a single sequence update. -/
def check (p : Schema.Program) : Claim → Bool
  | .obligation g => Law.accepts p g || SumLaw.accepts p g
  | .example _ => false

variable {p : Schema.Program} {c : Claim} {t : Packet} {i fuel n : Nat}

theorem sound [m : Meaning] (facts : Follows p m) (ok : check p c = true) :
    @Claim.valid m p c := by
  cases c with
  | «example» _ => contradiction
  | obligation g =>
    rcases Bool.or_eq_true_iff.mp ok with bitOrPair | sum
    · exact Law.valid facts bitOrPair
    exact SumLaw.valid facts sum

def method (fuel rounds : Nat) : Method where
  solve p c := (ReadAlias.method fuel rounds).solve p c || check p c
  sound facts ok := by
    rcases Bool.or_eq_true_iff.mp ok with old | fresh
    · exact (ReadAlias.method fuel rounds).sound facts old
    exact sound facts fresh

theorem retains (ok : (ReadAlias.method fuel n).solve p c = true) :
    (method fuel n).solve p c = true :=
  Bool.or_eq_true_iff.mpr (.inl ok)

theorem frontier :
    work (method fuel n) p t =
      (work (ReadAlias.method fuel n) p t).filter (fun q => !check p (weaken q.1)) := by
  simp only [work,method,List.filter_filter,Bool.not_or,Bool.and_comm]

theorem reduces (left : (c,i) ∈ work (method fuel n) p t) :
    (c,i) ∈ work (equations fuel) p t := by
  rw [frontier] at left
  exact ReadAlias.reduces (List.mem_filter.mp left).1

def localLaws (p : Schema.Program) (t : Packet) : Bool :=
  (Discharged.extra t).all fun g => check p (weaken (.obligation g))

theorem validated (ok : localLaws p t = true) {g : Obligation}
    (inside : g ∈ Discharged.extra t) {m : Meaning} (facts : Follows p m) :
    Carriers.Valid m p g :=
  lifted (c := .obligation g) (sound facts (List.all_eq_true.mp ok g inside))

theorem publicOnly (ok : localLaws p t = true) (left : (c,i) ∈ work (method fuel n) p t) :
    (published t)[i]? = some c := by
  obtain ⟨index,miss⟩ := originalIndex.mp left
  unfold Carriers.rows at index
  by_cases inRange : i < (published t).length
  · rwa [List.getElem?_append_left inRange] at index
  rw [List.getElem?_append_right (Nat.le_of_not_lt inRange)] at index
  obtain ⟨g,inside,rfl⟩ := List.mem_map.mp (List.mem_iff_getElem?.mpr ⟨_,index⟩)
  have solved : (method fuel n).solve p (weaken (.obligation g)) = true :=
    Bool.or_eq_true_iff.mpr (.inr (List.all_eq_true.mp ok g inside))
  rw [miss] at solved
  contradiction

#print axioms sound
#print axioms retains
#print axioms frontier
#print axioms reduces
#print axioms validated
#print axioms publicOnly
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Instances
