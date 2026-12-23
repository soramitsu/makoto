import WideMixRanges

/-! The post-move frame retains every array and checked alias. The
helper sees all loans from that same frame. Every root has a distinct
formal, so the order in which the snapshot is built is immaterial. -/
namespace Makoto.S1.WideMix
open Forest (Roots State)
open Loans

variable {q : Shape} {s : Frame} {a : Roots} {k n j : Nat} {x : Int}

theorem separated (s : Frame) (n : Nat) (js : List Nat) (nodup : js.Nodup) :
    pairs s (js.map (loan n)) = true := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    obtain ⟨miss,distinct⟩ := List.nodup_cons.mp nodup
    rw [List.map_cons,pairs,Bool.and_eq_true]
    refine ⟨?_,ih distinct⟩
    apply List.all_eq_true.mpr
    intro l mem
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp mem
    have ne : i ≠ j := fun eq => miss (eq.symm ▸ h)
    simp [apart,loan,ne]

theorem plan_ok (s : Frame) (n : Nat) : (plan n).check s = true := by
  have ids : (plan n).formals = List.range (n+1) := by
    rw [List.range_succ]
    simp [Mixed.Plan.formals,plan,List.map_map,Function.comp_def,loan]
  have own : (plan n).loans.all (fun l => Mixed.isolated l (.move (n+3))) = true := by
    apply List.all_eq_true.mpr
    intro l m
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp m
    have := List.mem_range.mp h
    simp [loan,Mixed.isolated,Mixed.away,slots] <;> omega
  simp only [Mixed.Plan.check,ids,decide_eq_true_eq.mpr List.nodup_range]
  simp only [plan] at own ⊢
  simp [Mixed.independent] at own ⊢
  exact own

theorem stable_plan (n : Nat) : stable (plan n).loans = true := by
  unfold stable
  apply List.all_eq_true.mpr
  intro l m
  obtain ⟨j,h,rfl⟩ := List.mem_map.mp m
  have distinct (i : Nat) (late : n ≤ i) :
      (plan n).loans.all (fun l => !l.exclusive || i != l.place.root) = true := by
    apply List.all_eq_true.mpr
    intro d hd
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
    have := List.mem_range.mp hk
    simp [loan,show i ≠ k by omega]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨distinct (slots n j) (by unfold slots; omega),
     distinct (slots n j+1) (by unfold slots; omega)⟩,rfl⟩

def Shape.views (q : Shape) (a : Roots) (k : Nat) : Roots :=
  fun j => Chain.part (a j) k (q.stop j)

theorem view_read (ok : q.Safe) (le : k ≤ q.limit) (base : State q.sizes s a)
    (ends : CheckedAt q s k q.n) (lt : j < q.n) :
    read s (loan q.n j) = some (.array (q.views a k j)) := by
  obtain ⟨lo,hi⟩ := Shape.room ok le lt
  exact Chain.read_part j (j != 0) (base.root _ lt) ((base.typed _ lt).live .read)
    (ends _ lt) lo (by rw [base.len _ lt]; exact hi)

theorem prepare_ok (ok : q.Safe) (le : k ≤ q.limit) (base : State q.sizes s a)
    (ends : CheckedAt q s k q.n) (box : s (q.n+3) = some (.box (.num .u8 x))) :
    ∃ e, Mixed.prepare s (plan q.n) = some (Mixed.caller s (plan q.n),e) ∧
      (∀ j < q.n, e j = some (.array (q.views a k j))) ∧
      e q.n = some (.box (.num .u8 x)) := by
  have view (j : Nat) (h : j < q.n) := view_read ok le (saved_state base) ends.saved h
  have move := Chain.move_box (dst := q.n+2) box
  have valid : Mixed.Ready s (plan q.n) := by
    refine ⟨plan_ok _ _,?_,separated _ _ _ List.nodup_range,stable_plan _,?_⟩
    · intro l m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨_,_,move⟩
    intro l m
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp m
    exact ⟨_,view j (List.mem_range.mp h)⟩
  obtain ⟨e,init,bound⟩ := valid.prepare
  refine ⟨e,init,?_,?_⟩
  · intro j lt
    obtain ⟨v,seen,slot⟩ := bound.loans (loan q.n j)
      (List.mem_map_of_mem (List.mem_range.mpr lt))
    rw [view j lt] at seen
    cases seen
    exact slot
  obtain ⟨v,t,seen,slot⟩ := bound.values (q.n,.move (q.n+3)) List.mem_cons_self
  change operand s (.move (q.n+3)) = _ at seen
  rw [move] at seen
  cases seen
  exact slot

end Makoto.S1.WideMix
