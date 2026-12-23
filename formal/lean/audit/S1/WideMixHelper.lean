import WideMixBody

/-! Load the shared byte once. The boxed byte is written to formal 1,
then each remaining exclusive formal receives the shared byte. -/
namespace Makoto.S1.WideMix
open Forest (Roots)
open Chain (mark runBody)
open Loans

variable {n : Nat} {xs : Roots} {s : Frame} {v : Value} {x : Int}
  {p : Schema.Program} {q : Shape}

def stored (x : Int) (v : Value) (j : Nat) := if j = 1 then Value.num .u8 x else v

set_option maxHeartbeats 1800000 in
theorem run_put (parsed : helperBody n ((p.fns[5]?).bind (·.body)) = true)
    (arity : 3 ≤ n) (views : Views n xs)
    (slots : ∀ j < n, s j = some (.array (xs j))) (box : s n = some (.box (.num .u8 x)))
    (hit : (xs 0)[0]? = some v) (copy : v.allowed .copy = true) :
    ∃ t, Chain.runAt p 5 s = some t ∧ t n = none ∧ t 0 = s 0 ∧
      ∀ j < n, j ≠ 0 → t j = some (.array ((xs j).set 0 (stored x v j))) := by
  unfold helperBody at parsed
  split at parsed
  · rename_i i _ y a _ j _ u z _ d w _ tail body
    simp only [Bool.and_eq_true,beq_iff_eq] at parsed
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨e1,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩,e7⟩,e8⟩,next⟩ := parsed
    subst i y a j u z d w
    let m := mark s (n+1)
    let l := setSlot m (n+2) (some v)
    let b := mark l (n+3)
    let r := setSlot (setSlot b n none) (n+4) (some (.num .u8 x))
    let f := setSlot r 1 (some (.array ((xs 1).set 0 (.num .u8 x))))
    have zero : 0 < n := by omega
    have one : 1 < n := by omega
    have check := Chain.bounds_zero (n := n+1) 0 (slots 0 zero) (views.live _ zero) (views.size _ zero)
    have read := Chain.load_zero (s := m) (src := 0) (a := n+1) (dst := n+2) 1
      ((slot_frame _ _ (by omega)).trans (slots _ zero)) (Chain.mark_index _ _) hit copy
    have early (i : Nat) (lt : i ≤ n) : l i = s i :=
      (slot_frame _ _ (by omega)).trans (slot_frame _ _ (by omega))
    have checkBox := Chain.bounds_zero (n := n+3) 2 ((early 1 (by omega)).trans (slots _ one))
      (views.live _ one) (views.size _ one)
    have opened := Chain.unpack (s := b) (src := n) (dst := n+4) 3
      ((slot_frame _ _ (by omega)).trans ((early n (by omega)).trans box))
    have off (i : Nat) (lt : i ≤ n+2) (ne : i ≠ n) : r i = l i :=
      (slot_frame _ _ (by omega)).trans
        ((slot_frame _ _ ne).trans (slot_frame _ _ (by omega)))
    have idx : index r (n+3) = some 0 := by
      have eq : r (n+3) = mark l (n+3) (n+3) :=
        (slot_frame _ _ (by omega)).trans (slot_frame _ _ (by omega))
      simpa only [index,eq] using Chain.mark_index l (n+3)
    have write := Chain.store (s := r) (i := 1) (j := n+4) (v := .num .u8 x) 4
      ((off 1 (by omega) (by omega)).trans ((early 1 (by omega)).trans (slots _ one))) idx
      (views.size _ one) (if_pos rfl) rfl
    have same (i : Nat) (lt : i < n) (ne : i ≠ 1) : f i = s i :=
      (slot_frame _ _ ne).trans ((off i (by omega) (by omega)).trans (early _ (by omega)))
    have below (i : Nat) (mem : i ∈ List.range' 2 (n-2)) : i < n := by
      rw [List.mem_range'_1] at mem
      omega
    have unchanged (i : Nat) (mem : i ∈ List.range' 2 (n-2)) : f i = some (.array (xs i)) := by
      have h := below _ mem
      rw [List.mem_range'_1] at mem
      exact (same _ h (by omega)).trans (slots _ h)
    have value : f (n+2) = some v :=
      (slot_frame _ _ (by omega)).trans ((off _ (by omega) (by omega)).trans (if_pos rfl))
    obtain ⟨out,run,result,keep⟩ := copies_ok next below (List.nodup_range' ..) views unchanged value copy
    refine ⟨out,?_,?_,?_,?_⟩
    · unfold Chain.runAt
      rw [body]
      dsimp only [r,b,l,m] at read checkBox opened write
      simp only [runBody,Mixed.place,Mixed.project,List.map,check,read,checkBox,opened,write,
        Except.toOption,Bind.bind,Option.bind]
      exact run
    · rw [keep _ (by omega) (by rw [List.mem_range'_1]; omega)]
      exact (slot_frame _ _ (by omega)).trans ((slot_frame _ _ (by omega)).trans (if_pos rfl))
    · exact (keep _ (by omega) (by rw [List.mem_range'_1]; omega)).trans (same _ zero (by omega))
    intro h lt nonzero
    by_cases eq : h = 1
    · subst h
      rw [keep _ (by omega) (by rw [List.mem_range'_1]; omega)]
      exact if_pos rfl
    rw [stored,if_neg eq]
    exact result _ (by rw [List.mem_range'_1]; omega)
  contradiction

end Makoto.S1.WideMix
