import ScatterMixBorrow

/-! Each exclusive return replaces a checked window of the *current*
array. Prove that every later window is unchanged even when it shares
the root with this write. This rules out reusing a stale root snapshot. -/
namespace Makoto.S1.ScatterMix
open Forest (Roots State)
open Loans
open WideMix (stored)

variable {n dst i j : Nat} {root k stop : Nat → Nat} {sizes : List Nat}
    {s : Frame} {a : Roots} {p : Schema.Program} {x : Int} {v : Value}
variable {out : Frame}

theorem Layout.view_preserved (ok : Layout n root dst k stop sizes)
    (li : i < n) (lj : j < n) (ne : i ≠ j) :
    views root k stop (update root k x v i a) j = views root k stop a j := by
  unfold views update
  split
  · rename_i same
    have sep := ok.apart i li j lj ne same.2.symm
    have := (ok.room i li).1
    apply List.ext_getElem?
    intro d
    simp only [Chain.part,List.getElem?_take,List.getElem?_drop]
    split
    · exact List.getElem?_set_ne (by omega)
    rfl
  rfl

def Results (root k stop : Nat → Nat) (a : Roots) (x : Int) (v : Value) (out : Frame)
    (js : List Nat) :=
  ∀ j ∈ js, j ≠ 0 → out j = some (.array ((views root k stop a j).set 0 (stored x v j)))

theorem restore_all (ok : Layout n root dst k stop sizes)
    (js : List Nat) (inside : ∀ j ∈ js, j < n) (distinct : js.Nodup)
    (base : State sizes s a) (ends : CheckedAt dst s k stop n)
    (ret : Results root k stop a x v out js)
    (typed : ∀ j, ∃ y : Int, stored x v j = .num .u8 y ∧ Ty.u8.Fits y) :
    ∃ t, restore out (js.map (loan root dst)) s = some t ∧
      State sizes t (effect root k x v js a) ∧ ∀ j ≥ sizes.length, t j = s j := by
  induction js generalizing s a with
  | nil => exact ⟨s,rfl,base,fun _ _ => rfl⟩
  | cons j js ih =>
    have lt := inside j List.mem_cons_self
    have bound := ok.bound j lt
    have step : ∃ u, restore out [loan root dst j] s = some u ∧
        State sizes u (update root k x v j a) ∧ ∀ i ≥ sizes.length, u i = s i := by
      by_cases eq : j = 0
      · subst j
        have unchanged : update root k x v 0 a = a := by funext; simp [update]
        exact ⟨s,rfl,unchanged.symm ▸ base,fun _ _ => rfl⟩
      obtain ⟨lo,hi⟩ := ok.room _ lt
      rw [← base.len _ bound] at hi
      have done := Chain.restore_one (a := Chain.spanOf (slots dst j) (k j) (stop j))
        (base.root _ bound) (ends _ lt).1 (ends _ lt).2 lo hi (ret j List.mem_cons_self eq)
      have ex : loan root dst j =
          Window.slice (root j) j (Chain.spanOf (slots dst j) (k j) (stop j)) true := by
        simp [loan,Window.slice,Chain.spanOf,eq]
      rw [ex]
      refine ⟨_,done,⟨?_,?_,?_⟩,fun _ _ => slot_frame _ _ (by omega)⟩
      · intro i li
        simp only [update,eq,ne_eq,not_false_eq_true,true_and]
        split
        · rename_i same
          subst i
          exact if_pos rfl
        exact (slot_frame _ _ (by assumption)).trans (base.root _ li)
      · intro i li
        simp [update,apply_ite List.length,base.len i li]
      intro i li
      unfold update
      split
      · exact (base.typed i li).set _ (typed _)
      exact base.typed i li
    obtain ⟨u,one,done,keep⟩ := step
    have fixed : CheckedAt dst u k stop n := by
      have := ok.fresh
      intro i h
      exact (ends i h).agree (keep _ (by unfold slots; omega)) (keep _ (by unfold slots; omega))
    obtain ⟨miss,nodup⟩ := List.nodup_cons.mp distinct
    have tail : ∀ i ∈ js, i < n := fun _ m => inside _ (List.mem_cons_of_mem _ m)
    have valid : Results root k stop (update root k x v j a) x v out js := by
      intro i m ne
      rw [ok.view_preserved lt (tail _ m) (fun eq => miss (eq.symm ▸ m))]
      exact ret _ (List.mem_cons_of_mem _ m) ne
    obtain ⟨t,run,res,off⟩ := ih tail nodup done fixed valid
    exact ⟨t,(restore_append (js.map (loan root dst)) one).trans run,res,
      fun i ge => (off i ge).trans (keep i ge)⟩

theorem finish_ok (ok : Layout n root dst k stop sizes)
    (base : State sizes s a) (ends : CheckedAt dst s k stop n)
    (ret : Results root k stop a x v out (List.range n))
    (typed : ∀ j, ∃ y : Int, stored x v j = .num .u8 y ∧ Ty.u8.Fits y) :
    ∃ t, Mixed.finish (plan n root dst) s out .unit = some t ∧
      State sizes t (effect root k x v (List.range n) a) ∧ ∀ j ≥ sizes.length, t j = s j := by
  have available : Mixed.returned (plan n root dst) out = true := by
    apply List.all_eq_true.mpr
    intro l m
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp m
    by_cases eq : j = 0
    · subst j
      rfl
    have bound := ok.bound j (List.mem_range.mp h)
    have byte : (stored x v j).allowed .read = true := by
      obtain ⟨_,isByte,_⟩ := typed j
      rw [isByte]
      rfl
    have good : allowedAll .read ((views root k stop a j).set 0 (stored x v j)) = true :=
      allowed_all_iff.mpr (Chain.allowed_set
        (allowed_all_iff.mp (Chain.part_live ((base.typed _ bound).live .read))) byte)
    simp [loan,readSlot,ret j h eq,Value.allowed,good,guard]
  obtain ⟨t,run,res,off⟩ := restore_all ok (List.range n) (fun _ => List.mem_range.mp)
    List.nodup_range base ends ret typed
  refine ⟨t,?_,res,off⟩
  simp only [Mixed.finish,available]
  change (restore out ((List.range n).map (loan root dst)) s).bind _ = _
  rw [run]
  rfl

end Makoto.S1.ScatterMix
