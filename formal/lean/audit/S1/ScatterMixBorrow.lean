import ScatterMixLayout

/-! Check every same-root pair on the post-move caller. Restoring
earlier exclusive views cannot replace a later checked index. -/
namespace Makoto.S1.ScatterMix
open Forest (Roots State)
open Loans

variable {n dst i j : Nat} {root k stop : Nat → Nat} {sizes : List Nat}
    {s : Frame} {a : Roots} {p : Schema.Program} {x : Int} {v : Value}

theorem saved (s : Frame) (n : Nat) (root : Nat → Nat) (dst i : Nat) :
    Mixed.caller s (plan n root dst) i = if dst+1 = i then none else s i := by
  simp [Mixed.caller,Mixed.Plan.moved,plan,Mixed.moving]

theorem Layout.saved_state (ok : Layout n root dst k stop sizes) (base : State sizes s a) :
    State sizes (Mixed.caller s (plan n root dst)) a :=
  base.agree fun _ _ => by have := ok.fresh; rw [saved,if_neg (by omega)]

theorem CheckedAt.saved (indices : CheckedAt dst s k stop n) :
    CheckedAt dst (Mixed.caller s (plan n root dst)) k stop n := by
  intro j lt
  apply (indices _ lt).agree <;> rw [ScatterMix.saved,if_neg (by unfold slots; omega)]

theorem separated (ok : Layout n root dst k stop sizes) (ends : CheckedAt dst s k stop n)
    (js : List Nat) (inside : ∀ j ∈ js, j < n) (nodup : js.Nodup) :
    pairs s (js.map (loan root dst)) = true := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    obtain ⟨miss,distinct⟩ := List.nodup_cons.mp nodup
    rw [List.map_cons,pairs,Bool.and_eq_true]
    refine ⟨?_,ih (fun _ m => inside _ (List.mem_cons_of_mem _ m)) distinct⟩
    apply List.all_eq_true.mpr
    intro l mem
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp mem
    have ne : i ≠ j := fun eq => miss (eq.symm ▸ h)
    by_cases same : root i = root j
    · have li := inside i List.mem_cons_self
      have lj := inside j (List.mem_cons_of_mem _ h)
      have diff : slots dst i ≠ slots dst j := by unfold slots; omega
      have sep : separate s (loan root dst i).place.path (loan root dst j).place.path = true := by
        simp only [loan,separate,diff, false_and, if_false,(ends _ li).1,(ends _ li).2,
          (ends _ lj).1,(ends _ lj).2,Bool.or_eq_true,decide_eq_true_eq]
        rcases ok.apart i li j lj ne same with le | le
        · exact .inl (.inr le)
        exact .inr le
      simp [apart,sep]
    simp [apart,loan,same]

theorem plan_ok (ok : Layout n root dst k stop sizes) (s : Frame) :
    (plan n root dst).check s = true := by
  have ids : (plan n root dst).formals = List.range (n+1) := by
    rw [List.range_succ]
    simp [Mixed.Plan.formals,plan,List.map_map,Function.comp_def,loan]
  have own : (plan n root dst).loans.all (fun l => Mixed.isolated l (.move (dst+1))) = true := by
    apply List.all_eq_true.mpr
    intro l m
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp m
    have := ok.bound j (List.mem_range.mp h)
    have := ok.fresh
    simp [loan,Mixed.isolated,Mixed.away,slots] <;> omega
  simp only [Mixed.Plan.check,ids,decide_eq_true_eq.mpr List.nodup_range]
  simp only [plan] at own ⊢
  simp [Mixed.independent] at own ⊢
  exact own

theorem stable_plan (ok : Layout n root dst k stop sizes) : stable (plan n root dst).loans = true := by
  unfold stable
  apply List.all_eq_true.mpr
  intro l m
  obtain ⟨j,h,rfl⟩ := List.mem_map.mp m
  have distinct (i : Nat) (late : dst ≤ i) :
      (plan n root dst).loans.all (fun l => !l.exclusive || i != l.place.root) = true := by
    apply List.all_eq_true.mpr
    intro d hd
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
    have := ok.bound u (List.mem_range.mp hu)
    have := ok.fresh
    simp [loan,show i ≠ root u by omega]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨distinct (slots dst j) (by unfold slots; omega),
     distinct (slots dst j+1) (by unfold slots; omega)⟩,rfl⟩

theorem view_read (ok : Layout n root dst k stop sizes) (base : State sizes s a)
    (ends : CheckedAt dst s k stop n) (lt : j < n) :
    read s (loan root dst j) = some (.array (views root k stop a j)) := by
  obtain ⟨lo,hi⟩ := ok.room j lt
  have bound := ok.bound j lt
  exact Chain.read_part j (j != 0) (base.root _ bound) ((base.typed _ bound).live .read)
    (ends _ lt) lo (by rw [base.len _ bound]; exact hi)

theorem prepare_ok (ok : Layout n root dst k stop sizes) (base : State sizes s a)
    (ends : CheckedAt dst s k stop n) (box : s (dst+1) = some (.box (.num .u8 x))) :
    ∃ e, Mixed.prepare s (plan n root dst) = some (Mixed.caller s (plan n root dst),e) ∧
      (∀ j < n, e j = some (.array (views root k stop a j))) ∧
      e n = some (.box (.num .u8 x)) := by
  have view (j : Nat) (h : j < n) := view_read ok (ok.saved_state base) ends.saved h
  have move := Chain.move_box (dst := dst) box
  have valid : Mixed.Ready s (plan n root dst) := by
    refine ⟨plan_ok ok _,?_,separated ok ends.saved _ (fun _ => List.mem_range.mp) List.nodup_range,
      stable_plan ok,?_⟩
    · intro l m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨_,_,move⟩
    intro l m
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp m
    exact ⟨_,view j (List.mem_range.mp h)⟩
  obtain ⟨e,init,bound⟩ := valid.prepare
  refine ⟨e,init,?_,?_⟩
  · intro j lt
    obtain ⟨v,seen,slot⟩ := bound.loans (loan root dst j)
      (List.mem_map_of_mem (List.mem_range.mpr lt))
    rw [view j lt] at seen
    cases seen
    exact slot
  obtain ⟨v,t,seen,slot⟩ := bound.values (n,.move (dst+1)) List.mem_cons_self
  change operand s (.move (dst+1)) = _ at seen
  rw [move] at seen
  cases seen
  exact slot

end Makoto.S1.ScatterMix
