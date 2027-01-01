import WindowsWorkerForget
import WindowsWorkerMerge
import WindowsWorkerRealize
import WindowsWorkerExt

/-! A characterization of list traces by two independent histories.
    Validity fixes the representation of the final ordered list. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows.Links
set_option autoImplicit false
variable {V : Type} {s t : State V} {k : Nat} {xs ys : List (Change V)}

theorem concrete (hs : Valid s) (ht : Valid t) :
    Trace s xs t ↔ Interleaving (view s) xs (view t) := by
  refine ⟨fun trace => (projects hs trace).2,fun run => ?_⟩
  obtain ⟨u,trace,ok,same⟩ := realizes hs run
  rwa [extensional ok ht same] at trace

theorem splitWorker (hs : Valid s) (ht : Valid t) (child : 1 < k) (old : k ≤ s.last) :
    Trace s xs t ↔
      Interleaving ((view s).put k none) (xs.flatMap (apart k)) ((view t).put k none) ∧
      Run (find k s.rows) (xs.flatMap (actions k)) (find k t.rows) ∧
      (∀ a e, (a,e) ∈ xs.flatMap (actions k) → a ≠ .reserve k) := by
  have lt : k < (view s).next := Nat.lt_succ_of_le old
  rw [concrete hs ht]
  constructor
  · intro run
    have off := Split.forget lt run
    exact ⟨off.1,(projectWorker lt run).2,off.2⟩
  · rintro ⟨off,own,safe⟩
    have all := Split.merge (s := (view s).put k none)
      (u := (view s).read k) (v := (view t).read k) child lt off own safe
    rwa [Split.overwrite,Split.overwrite,Split.unchanged,Split.unchanged] at all

/-- The target worker may change its own order and move past unrelated
    operations. The exact final list and counter stay unchanged. -/
theorem shuffle (ok : Valid s) (history : Trace s xs t) (child : 1 < k) (old : k ≤ s.last)
    (off : ys.flatMap (apart k) = xs.flatMap (apart k))
    (own : Run (find k s.rows) (ys.flatMap (actions k)) (find k t.rows))
    (safe : ∀ a e, (a,e) ∈ ys.flatMap (actions k) → a ≠ .reserve k) :
    Trace s ys t := by
  have ht := (projects ok history).1
  apply (splitWorker ok ht child old).mpr
  exact ⟨by rw [off]; exact ((splitWorker ok ht child old).mp history).1,own,safe⟩

#print axioms concrete
#print axioms splitWorker
#print axioms shuffle
end Makoto.S1.Cooperative.Lifecycle.Windows.Links
