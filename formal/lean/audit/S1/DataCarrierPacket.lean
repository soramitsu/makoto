import DataCarrierMethod

/-! Check public claims and internal call laws with the same domain.
    Keep repeated claims at their individual positions. -/
namespace Makoto.S1.Raw.Full.Goal.Carriers.Live
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi

def work (s : Method) (p : Schema.Program) (t : Packet) : List (Claim × Nat) :=
  (rows t).zipIdx.filter fun pair => !s.solve p (weaken pair.1)

def Unresolved (s : Method) (p : Schema.Program) (t : Packet) :=
  ∀ m, Follows p m → ∀ item ∈ work s p t, TrueFor m p item.1

def Complete (p : Schema.Program) (t : Packet) :=
  ∀ m, Follows p m → ∀ c ∈ rows t, TrueFor m p c

variable {s : Method} {p : Schema.Program} {t : Packet} {i : Nat} {c : Claim}

theorem originalIndex :
    (c,i) ∈ work s p t ↔ (rows t)[i]? = some c ∧ s.solve p (weaken c) = false := by
  simp [work,List.mem_zipIdx_iff_getElem?]

theorem exactly : Unresolved s p t ↔ Complete p t := by
  constructor
  · intro h m facts g mem
    obtain ⟨j,index⟩ := List.mem_iff_getElem?.mp mem
    cases ok : s.solve p (weaken g) with
    | true => exact solved facts ok
    | false => exact h m facts _ (originalIndex.mpr ⟨index,ok⟩)
  · intro h m facts pair hit
    obtain ⟨g,j⟩ := pair
    exact h m facts g (List.mem_iff_getElem?.mpr ⟨j,(originalIndex.mp hit).1⟩)

theorem publicGoals (all : Complete p t) : Generated.AllGoals p t :=
  fun m facts g mem => entails (all m facts g (List.mem_append_left _ mem))

theorem internalLaws (all : Complete p t) {g : Obligation} (inside : g ∈ extra t) :
    ∀ m, Follows p m → Carriers.Valid m p g :=
  fun m facts => all m facts (.obligation g) (List.mem_append_right _ (List.mem_map.mpr ⟨g,inside,rfl⟩))

theorem closed (noneLeft : work s p t = []) : Complete p t := by
  apply (exactly (s := s)).mp
  intro _ _ _ occurs
  rw [noneLeft] at occurs
  contradiction

#print axioms originalIndex
#print axioms exactly
#print axioms publicGoals
#print axioms internalLaws
#print axioms closed
end Makoto.S1.Raw.Full.Goal.Carriers.Live
