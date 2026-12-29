import HostCellConstructorRights

/-! Reduce the scheduler's progress premises to the unhandled
    actions of the caller. A constructor creates exactly one new right
    and the checked wrapper can only retain existing rights. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

open Tasks.Rights (Policy Transfer Responsive Replies SafeProgress)

variable {p : Schema.Program} {b : Raw.Budget} {obs : Machine.Obs} {q : Node obs}
    {i t id : Nat} {r : Pool obs} {d : Request} {x : Wrap}

variable {s : Contract obs} {o : Heap.Oracle} {rest : Driver obs} {tags : WorkerTags}

def Others (s : Contract obs) (p : Schema.Program) (b : Raw.Budget)
    (rest : Driver obs) (tags : WorkerTags) : Prop :=
  ∀ t q, Separate q → s.frame t q → make p b q = none → wrapper p b q = none →
    ∀ o, Transfer (permits p tags) (machine p b o rest) q (rest.dispatch q) ∧ Replies (rest.dispatch q)

theorem localRule (all : AllGoals s p b rest) (others : Others s p b rest tags)
    (valid : (spec s p b).frame t q) (o : Heap.Oracle) :
    Transfer (permits p tags) (machine p b o rest) q ((machine p b o rest).dispatch q) ∧
    Replies ((machine p b o rest).dispatch q) := by
  obtain ⟨apart,ready|pending⟩ := valid
  · cases made : make p b q with
    | some d =>
      have act : (machine p b o rest).dispatch q =
          .newCell d.cell (registered p b q d) := by simp [machine,driver,made]
      rw [act]
      exact ⟨fun j => ⟨false,(issuedSlot (prepared made) tags j).2⟩,trivial⟩
    | none =>
      have goals := all t q apart ready o
      rw [Goals,made] at goals
      have act : (machine p b o rest).dispatch q = rest.dispatch q := by
        simp only [machine,driver,made,fallback,goals.1]
      rw [act]
      exact others t q apart ready made goals.1 o
  · obtain ⟨a,d,x,j,pos,made,pack,rfl,_⟩ := pending
    have ok := (scanned made pack pos).1
    have w := verified ok
    simp only [machine,driver,exclusive w,fallback,ok]
    exact ⟨keeps w tags o,trivial⟩

theorem policy (all : AllGoals s p b rest) (others : Others s p b rest tags)
    (o : Heap.Oracle) :
    Policy (permits p tags) (machine p b o rest) (spec s p b) ∧
    Responsive (machine p b o rest) (spec s p b) :=
  ⟨fun _ _ h => (localRule all others h o).1,fun _ _ h => (localRule all others h o).2⟩

theorem safe {bs : List UInt8} (decoded : Raw.decodeAll bs = some p)
    (all : AllGoals s p b rest) (others : Others s p b rest tags) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧
    ∀ t q, Separate q → s.frame t q → (∀ i, q.aux i = none) → ∀ o out,
      Tasks.Reachable (machine p b o rest) (Tasks.initial t q) out →
        out.valid (spec s p b) t ∧
        SafeProgress (permits p tags) (machine p b o rest) (spec s p b) t out := by
  refine ⟨Raw.uniqueAt decoded,?_⟩
  intro t q apart beginAt blank o out path
  obtain ⟨transfer,replies⟩ := policy all others o
  refine ⟨sound all apart beginAt o out path,
    safeProgress all transfer replies apart beginAt ?_ path⟩
  rintro _ ⟨i,_,_,_,_,_,someSlot,_⟩
  rw [blank i] at someSlot
  contradiction

#print axioms localRule
#print axioms policy
#print axioms safe
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
