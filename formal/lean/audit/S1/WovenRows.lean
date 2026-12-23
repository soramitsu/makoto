import WovenGoals

/-! Invert ordered range checks. The length argument uses each guarded
splice separately, including all replies and the allocation refusal. -/
namespace Makoto.S1.Woven
open Projection
open Cross (Vars Facts)
open Forest (Lengths size)
namespace Site
variable {a : Site} {vs : Vars} {hs : Facts} {ρ : Env} {j : Nat}

theorem rows_iff : Valid (a.rows vs hs) ↔
    (∀ j < a.n, Valid (a.pair vs hs j)) ∧ (∀ j < a.n, (a.pre vs hs j).valid) := by
  rw [rows,ArrayCall.valid_append]
  constructor
  · rintro ⟨actual,formal⟩
    exact ⟨fun _ lt _ mem => actual _ (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr lt,mem⟩),
      fun _ lt => formal _ (List.mem_map_of_mem (List.mem_range.mpr lt))⟩
  rintro ⟨actual,formal⟩
  constructor
  · intro r hr
    obtain ⟨i,mem,h⟩ := List.mem_flatMap.mp hr
    exact actual i (List.mem_range.mp mem) _ h
  intro r hr
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hr
  exact formal i (List.mem_range.mp mem)

theorem prior_iff : Holds ρ (a.prior hs j) ↔
    Holds ρ hs ∧ Holds ρ (a.s.grant a.n) ∧ ∀ i < j, Holds ρ (a.alias i) := by
  rw [prior,holds_append,holds_append,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · exact fun h i lt _ m => h _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr lt,m⟩)
  intro h y m
  obtain ⟨i,lt,mem⟩ := List.mem_flatMap.mp m
  exact h i (List.mem_range.mp lt) _ mem

theorem nonempty (h : Holds ρ (a.alias j)) :
    (Cross.required (a.s.root j) (a.slot j)).eval ρ 0 ↔ ρ.ints a.pos < ↑(a.shape.stop j) := by
  obtain ⟨⟨l,pos⟩,⟨r,_⟩,_,hi⟩ := Cross.bounds_iff.mp h
  rw [Cross.required_iff pos.1 hi,l,r]
  rfl

theorem sufficient
    (h : ∀ τ, Holds τ hs → Room a.shape (τ.ints a.pos) ∧ Lengths τ a.shape.sizes a.s.root) :
    Valid (a.rows vs hs) := by
  apply rows_iff.mpr
  constructor
  · intro i lt
    simp only [pair,valid_cons,valid_nil,and_true]
    constructor <;> intro τ pre
    · exact Int.le_of_lt (((h τ (prior_iff.mp pre).1).1.fits i lt).1)
    obtain ⟨r,len⟩ := h τ (prior_iff.mp pre).1
    change (a.shape.stop i : Int) ≤ ↑(τ.lists (a.s.root i)).length
    rw [len i lt]
    exact Int.ofNat_le.mpr (r.fits i lt).2
  intro i lt τ pre
  obtain ⟨base,_,aliases⟩ := prior_iff.mp pre
  exact (nonempty (aliases i lt)).mpr ((h τ base).1.fits i lt).1

theorem lengths (len : Lengths ρ a.shape.sizes a.s.root) (h : Holds ρ a.after) :
    Lengths ρ a.shape.sizes a.next.root := by
  obtain ⟨p,joins⟩ := holds_append.mp h
  obtain ⟨cases,grant⟩ := Chain.edges_iff.mp (holds_append.mp p).2
  intro i lt
  simp only [next]
  split
  · rename_i mem
    have pick := Chain.choose_iff.mp (show Holds ρ (Chain.chooseRoot
      (Cross.someTest (a.s.base+1) true) (Cross.someTest (a.s.base+1) false)
      (a.s.root i) (a.result i) (a.joined i)) from
        fun _ m => joins _ (List.mem_flatMap.mpr ⟨_,mem,m⟩))
    rcases cases with yes | no
    · rw [pick.1 yes,← len i lt]
      obtain ⟨pre,ret⟩ := holds_append.mp (grant yes)
      have rng : Holds ρ (a.alias i) :=
        fun _ m => (holds_append.mp pre).2 _ (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr lt,m⟩)
      obtain ⟨⟨_,lo⟩,_,ord,hi⟩ := Cross.bounds_iff.mp rng
      obtain ⟨first,last⟩ := holds_append.mp ret
      have eq := last _ (List.mem_map_of_mem mem)
      have width := (holds_append.mp first).2 _ (List.mem_map_of_mem mem)
      rw [show ρ.lists (a.result i) = _ from eq]
      exact splice_size lo.1 ord hi width
    rw [pick.2 no,len i lt]
  exact len i lt

end Site

end Makoto.S1.Woven
