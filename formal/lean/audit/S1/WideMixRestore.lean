import WideMixHelper

/-! Reinsert every exclusive result, keeping the suffix and prefix of
the same root and all other roots. Restoration never reads the contents
of a slot written by an earlier restoration. -/
namespace Makoto.S1.WideMix
open Forest (Roots State)
open Loans

variable {q : Shape} {a : Roots} {k : Nat} {s out : Frame} {v : Value} {x : Int}

def changed (a : Roots) (k : Nat) (x : Int) (v : Value) : Roots :=
  fun j => if j = 0 then a j else (a j).set k (stored x v j)

def Results (q : Shape) (a : Roots) (k : Nat) (x : Int) (v : Value) (out : Frame) :=
  ∀ j < q.n, j ≠ 0 → out j = some (.array ((q.views a k j).set 0 (stored x v j)))

theorem restore_all (js : List Nat) (inside : ∀ j ∈ js, j < q.n) (distinct : js.Nodup)
    (roots : ∀ j ∈ js, s j = some (.array (a j)))
    (ends : CheckedAt q s k q.n)
    (room : ∀ j < q.n, k < q.stop j ∧ q.stop j ≤ (a j).length)
    (ret : Results q a k x v out) :
    ∃ t, restore out (js.map (loan q.n)) s = some t ∧
      (∀ j ∈ js, t j = some (.array (changed a k x v j))) ∧
      ∀ j, j ∉ js → t j = s j := by
  induction js generalizing s with
  | nil => exact ⟨s,rfl,by simp,fun _ _ => rfl⟩
  | cons j js ih =>
    have step : ∃ u, restore out [loan q.n j] s = some u ∧
        u j = some (.array (changed a k x v j)) ∧ ∀ i, i ≠ j → u i = s i := by
      have root := roots j List.mem_cons_self
      by_cases eq : j = 0
      · subst j
        exact ⟨s,rfl,root,fun _ _ => rfl⟩
      have lt := inside j List.mem_cons_self
      obtain ⟨lo,hi⟩ := room _ lt
      have done := Chain.restore_one (a := Chain.spanOf (slots q.n j) k (q.stop j))
        root (ends _ lt).1 (ends _ lt).2 lo hi (ret j lt eq)
      have ex : loan q.n j = Window.slice j j (Chain.spanOf (slots q.n j) k (q.stop j)) true := by
        simp [loan,Window.slice,Chain.spanOf,eq]
      rw [ex,changed,if_neg eq]
      exact ⟨_,done,if_pos rfl,fun _ ne => slot_frame _ _ ne⟩
    obtain ⟨u,one,done,keep⟩ := step
    have lt := inside j List.mem_cons_self
    have fixed : CheckedAt q u k q.n := by
      intro i h
      exact (ends i h).agree (keep _ (by unfold slots; omega)) (keep _ (by unfold slots; omega))
    obtain ⟨miss,nodup⟩ := List.nodup_cons.mp distinct
    obtain ⟨t,run,res,off⟩ := ih (fun _ m => inside _ (List.mem_cons_of_mem _ m)) nodup
      (s := u) (fun _ m => (keep _ (fun eq => miss (eq ▸ m))).trans
        (roots _ (List.mem_cons_of_mem _ m))) fixed
    refine ⟨t,(restore_append (js.map (loan q.n)) one).trans run,?_,?_⟩
    · intro i mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact (off _ miss).trans done
      exact res _ m
    intro i mem
    obtain ⟨ne,absent⟩ := not_or.mp (mt List.mem_cons.mpr mem)
    exact (off _ absent).trans (keep _ ne)

theorem finish_ok (ok : q.Safe) (le : k ≤ q.limit) (base : State q.sizes s a)
    (ends : CheckedAt q s k q.n) (ret : Results q a k x v out) (live : v.allowed .read = true) :
    ∃ t, Mixed.finish (plan q.n) s out .unit = some t ∧
      (∀ j < q.n, t j = some (.array (changed a k x v j))) ∧
      ∀ j ≥ q.n, t j = s j := by
  have available : Mixed.returned (plan q.n) out = true := by
    apply List.all_eq_true.mpr
    intro l m
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp m
    by_cases eq : j = 0
    · subst j
      rfl
    have lt := List.mem_range.mp h
    have byte : (stored x v j).allowed .read = true := by
      unfold stored
      split
      · rfl
      exact live
    have good : allowedAll .read ((q.views a k j).set 0 (stored x v j)) = true :=
      allowed_all_iff.mpr (Chain.allowed_set
        (allowed_all_iff.mp (Chain.part_live ((base.typed j lt).live .read))) byte)
    simp [loan,readSlot,ret j lt eq,Value.allowed,good,guard]
  have room (j : Nat) (lt : j < q.n) : k < q.stop j ∧ q.stop j ≤ (a j).length := by
    rw [base.len j lt]
    exact Shape.room ok le lt
  obtain ⟨t,run,res,off⟩ := restore_all (List.range q.n) (fun _ => List.mem_range.mp)
    List.nodup_range (fun _ h => base.root _ (List.mem_range.mp h)) ends room ret
  refine ⟨t,?_,fun _ h => res _ (List.mem_range.mpr h),
    fun _ h => off _ (mt List.mem_range.mp (Nat.not_lt.mpr h))⟩
  simp only [Mixed.finish,available]
  change (restore out ((List.range q.n).map (loan q.n)) s).bind _ = _
  rw [run]
  rfl

end Makoto.S1.WideMix
