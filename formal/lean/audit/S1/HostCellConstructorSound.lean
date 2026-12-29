import HostCellConstructorGoals

/-! Safety is invariant under arbitrary interleaving, including a
    switch between registration and publication. New cells use
    the registry's positive next index. No constructor or wrapper
    obligation is assumed for a suspended frame. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {obs : Machine.Obs} {q : Node obs}
    {i t id : Nat} {r : Pool obs} {d : Request} {x : Wrap}

variable {s : Contract obs} {o : Heap.Oracle} {rest : Driver obs}
    {root : Tasks.Tag} {out : Tasks.State (Node obs) Raw.Full.Value Raw.Full.Fault}

theorem preserve (all : AllGoals s p b rest) (valid : r.Valid (spec s p b) root)
    (live : r.tasks.read i = some (.live t q))
    (fire : Tasks.Fire (machine p b o rest) r i t ((machine p b o rest).dispatch q) out) :
    out.valid (spec s p b) root := by
  obtain ⟨tag,apart,h⟩ := (valid.tasks.2 _ _ live).2
  rcases h with ready | pending
  · have goals := all t q apart ready o
    unfold Goals at goals
    cases made : make p b q with
    | none =>
      rw [made] at goals
      apply fire.preserves valid live
      simp only [machine,driver,made,fallback,goals.1]
      exact goals.2
    | some d =>
      rw [made] at goals
      obtain ⟨x,pack,returns⟩ := goals
      have new := prepared made
      obtain ⟨_,_,_,value⟩ := new.source
      have cell : (spec s p b).cell d.cell.tag d.cell.value := ⟨d.cell.kind,value.valid⟩
      have nextFrame : (spec s p b).frame t (registered p b q d r.cells.next) :=
        ⟨new.separate apart _,.inr ⟨q,d,x,_,valid.cells.1,made,pack,rfl,returns⟩⟩
      have act : (machine p b o rest).dispatch q =
          .newCell d.cell (registered p b q d) := by simp [machine,driver,made]
      rw [act] at fire
      cases fire
      exact ⟨valid.tasks.replace live ⟨tag,nextFrame⟩,valid.cells.push cell⟩
  · exact fire.preserves valid live (delivered apart pending o rest)

theorem reachable (all : AllGoals s p b rest) (valid : r.Valid (spec s p b) root)
    (path : Tasks.Reachable (machine p b o rest) (.running r) out) :
    out.valid (spec s p b) root := by
  induction path with
  | refl => exact valid
  | step _ move ih =>
    cases move with
    | schedule live fire => exact preserve all ih live fire

def Correct (s : Contract obs) (p : Schema.Program) (b : Raw.Budget)
    (rest : Driver obs) (t : Tasks.Tag) (q : Node obs) :=
  ∀ o, Tasks.Correct (machine p b o rest) (spec s p b) t q

theorem sound (all : AllGoals s p b rest) (apart : Separate q) (start : s.frame t q) :
    Correct s p b rest t q := by
  intro o out path
  have init : (spec s p b).frame t q := ⟨apart,.inl start⟩
  apply reachable all _ path
  exact ⟨(Tasks.Table.valid_empty _).push ⟨fun _ => rfl,init⟩,Tasks.Table.valid_empty _⟩

theorem fromBytes {bs : List UInt8} (decoded : Raw.decodeAll bs = some p)
    (all : AllGoals s p b rest) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧
    ∀ t q, Separate q → s.frame t q → Correct s p b rest t q :=
  ⟨Raw.uniqueAt decoded,fun _ _ => sound all⟩

#print axioms preserve
#print axioms reachable
#print axioms sound
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
