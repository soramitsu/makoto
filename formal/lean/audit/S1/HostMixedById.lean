import HostMixedBoundLabels

/-! The key determines a unique semantic claim. Looking up a claim
    by the observed identifier is equivalent to reading its original
    position. Distinct identical-looking claims remain separate. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

def keyOf (l : Line) := l.1.id

def lookup (ls : List Line) (key : String) := ls.filter fun l => keyOf l == key

variable {p : Schema.Program} {t : Packet} {seen : Ukehi.Inventory}
    {ls : List Line} {profile : Profile} {key : String}

theorem absent (no : key ∉ ls.map keyOf) : lookup ls key = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro l mem eq
  exact no (List.mem_map.mpr ⟨l,mem,eq_of_beq eq⟩)

theorem singleton {l : Line} (distinct : (ls.map keyOf).Nodup)
    (here : l ∈ ls) : lookup ls (keyOf l) = [l] := by
  induction ls with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    rcases List.mem_cons.mp here with rfl|rest
    · have none := absent distinct.1
      simp only [lookup,List.filter_cons,beq_self_eq_true,ite_true] at none ⊢
      rw [none]
    · have ne : keyOf x ≠ keyOf l :=
        fun eq => distinct.1 (List.mem_map.mpr ⟨l,rest,eq.symm⟩)
      have tail := ih distinct.2 rest
      simpa [lookup,ne] using tail

variable (h : Aligned p t profile seen ls)
include h

theorem Aligned.keys : (ls.map keyOf).Nodup := by
  have distinct := h.unique
  rw [← h.labels,List.map_map] at distinct
  exact distinct

theorem Aligned.byIndex {i : Nat} {k : Ukehi.Label} (pos : seen.goals[i]? = some k) :
    ∃ g, (published t)[i]? = some g ∧ ls[i]? = some (k,g) ∧ lookup ls k.id = [(k,g)] := by
  rw [← h.labels,List.getElem?_map] at pos
  obtain ⟨⟨_,g⟩,line,rfl⟩ := Option.map_eq_some_iff.mp pos
  exact ⟨g,by rw [← h.terms,List.getElem?_map,line];rfl,line,
    singleton h.keys (List.mem_iff_getElem?.mpr ⟨i,line⟩)⟩

def Answers [Meaning] (p : Schema.Program) (seen : Ukehi.Inventory) (ls : List Line) : Prop :=
  ∀ k ∈ seen.goals, ∃ g, lookup ls k.id = [(k,g)] ∧ g.valid p

variable [Meaning]

theorem Aligned.answers : Answers p seen ls ↔ ∀ g ∈ published t, g.valid p := by
  constructor
  · intro good g mem
    rw [← h.terms] at mem
    obtain ⟨⟨k,_⟩,inside,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,same,valid⟩ := good k (by rw [← h.labels];exact List.mem_map.mpr ⟨_,inside,rfl⟩)
    have solo := singleton h.keys inside
    cases List.cons.inj (solo.symm.trans same) |>.1
    exact valid
  intro good k mem
  obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨g,term,_,same⟩ := h.byIndex pos
  exact ⟨g,same,good g (List.mem_iff_getElem?.mpr ⟨i,term⟩)⟩

theorem Aligned.ordered :
    Ordered p t ↔ Answers p seen ls ∧ ∀ g ∈ extra t, g.Valid p := by
  rw [h.answers,divide h.generated]

theorem Aligned.service (version : profile = .two) : Ordered p t ↔ Answers p seen ls := by
  rw [h.ordered,h.external version]
  simp

#print axioms absent
#print axioms singleton
#print axioms Aligned.keys
#print axioms Aligned.byIndex
#print axioms Aligned.answers
#print axioms Aligned.ordered
#print axioms Aligned.service
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding
