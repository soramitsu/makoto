import DataRankedPrefix
import DataRankedSeeds

/-! The first two equations can leave the byte at minus one open.
    Later equations may depend on this choice, but do not introduce
    any additional freedom. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Prefix
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {p : Program} {u : Plan} {M N : Meaning}

theorem realizes (checked : check p 2 u = true) (ok : WorkspaceModel.recognized (part p 2) = true)
    (seed : Workspace.Row → Int) (allowed : ∀ xs, 0 ≤ seed xs ∧ seed xs < 256) :
    ∃ m, Follows p m ∧ ∀ xs, Workspace.total m xs (-1) = seed xs := by
  obtain ⟨b,eq,atSeed⟩ := Workspace.family ok seed allowed
  obtain ⟨m,sat,agree⟩ := extend checked eq
  refine ⟨m,sat,fun xs => ?_⟩
  rw [Workspace.total,(agree 1 (by decide)).1,atSeed]
  rfl

theorem determined (checked : check p 2 u = true) (ok : WorkspaceModel.recognized (part p 2) = true)
    (a : Follows p M) (b : Follows p N)
    (chosen : ∀ xs, Workspace.total M xs (-1) = Workspace.total N xs (-1)) :
    Same M N (fixed p.specFns.length) := by
  have left := (Workspace.equations ok).mp (restrict checked a)
  have right := (Workspace.equations ok).mp (restrict checked b)
  have agree : Workspace.total M = Workspace.total N := by
    have one := (Workspace.classify (Workspace.recurrence left)).2
    rw [show (fun xs => Workspace.total M xs (-1)) = (fun xs => Workspace.total N xs (-1)) from funext chosen] at one
    exact one.trans (Workspace.classify (Workspace.recurrence right)).2.symm
  have prior : Same M N (fixed 2) := by
    intro i hit
    have inside : i < 2 := of_decide_eq_true hit
    have eq : @Meaning.value M i = @Meaning.value N i := by
      funext vs
      match i with
      | 0 => exact (left.1 vs).trans (right.1 vs).symm
      | 1 => rw [left.2.1,right.2.1,agree]
      | _+2 => omega
    refine ⟨eq,?_⟩
    funext vs
    rw [propext (left.2.2 i vs inside),propext (right.2.2 i vs inside),eq]
  intro i hit
  have all := fun xs => unique checked prior a b i xs (of_decide_eq_true hit)
  exact ⟨funext fun xs => (all xs).1,funext fun xs => (all xs).2⟩

theorem freedom (checked : check p 2 u = true) (ok : WorkspaceModel.recognized (part p 2) = true)
    (a : Follows p M) (b : Follows p N) :
    Same M N (fixed p.specFns.length) ↔ ∀ xs, Workspace.total M xs (-1) = Workspace.total N xs (-1) := by
  refine ⟨?_,determined checked ok a b⟩
  intro all xs
  have bound : 2 ≤ p.specFns.length := by
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at checked
    exact checked.1.1.1
  rw [Workspace.total,Workspace.total,(all 1 (by unfold fixed; exact decide_eq_true bound)).1]

#print axioms realizes
#print axioms determined
#print axioms freedom
end Makoto.S1.Raw.Full.Goal.Ranked.Prefix
