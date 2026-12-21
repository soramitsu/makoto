import ForestModels

/-! The exit premises are satisfiable independently of every claimed
output length. In straight code, all allocations can fail. A loop can
exit at its first cut, and a recursive call can take its base case. -/
namespace Makoto.S1.Forest
open Projection
open Cross (Facts less test)
open Multi (scalar bit zeros envOf full fit array_zero)

variable {ns js : List Nat} {c : Code} {l v n u : Nat} {ρ : Env} {hs : Facts}
  {q : Shape} {p : Piece}

theorem straight_exit (ord : c.Bounded ns.length) (lim : l < 2^64) :
    ∃ τ, Holds τ (entry ns l ++ (c.gen ns.length ns.length (start ns.length)).facts) := by
  have ready := straight_reach (ns := ns) (Nat.zero_le l) lim
  obtain ⟨τ,_,_,_,_,exit⟩ := (ready.after (Code.skip ord)) []
  exact ⟨_,exit _ (Nat.le_refl _)⟩

theorem loop_exit (v : Nat) (js : List Nat) (lim : l < 2^64) :
    ∃ τ, Holds τ (loopExit ns l v js) := by
  let cells := before ns 0 ++ blanks ns js ++ [scalar 0,bit false]
  let τ := envOf cells
  have h : Multi.Fills τ 0 cells := full cells
  simp only [cells,Multi.fills_append,before_length,List.length_append,
    show (blanks ns js).length = js.length by simp [blanks],Nat.zero_add,Multi.fills_cons] at h
  obtain ⟨⟨a,b⟩,count,flag,_⟩ := h
  obtain ⟨_,_,init⟩ := before_facts a (Nat.zero_le l) lim
  refine ⟨Chain.pick τ 0,?_⟩
  simp only [loopExit,holds_append,init_iff,cut_arrays_iff,holds_cons,holds_nil,and_true,word_iff,
    less,test,E.eval]
  have zero : τ.ints (countSlot ns.length js) = 0 := count.1
  have off : τ.flags (countSlot ns.length js+1) = false := flag.2.1
  refine ⟨⟨init 0,?_⟩,?_,?_,?_,off⟩
  · intro j mem
    change Projection.Array (size ns j) (τ.lists (ns.length+3+js.idxOf j))
    rw [blanks_at b mem]
    exact array_zero _
  · change Word 64 (τ.ints (countSlot ns.length js))
    rw [zero]; unfold Word; decide
  · change τ.ints (countSlot ns.length js) ≤ ↑v
    rw [zero]; omega
  · change τ.flags (countSlot ns.length js+1) = decide (τ.ints (countSlot ns.length js) > 0)
    rw [off,zero]
    rfl

theorem rec_join_iff : Holds ρ (recJoin n u hs) ↔
    (ρ.flags (n+2) = true → Holds ρ hs) ∧
      ∀ j, j < n →
        (ρ.flags (n+2) = true → ρ.lists (u+n+n+j) = ρ.lists (u+n+j)) ∧
        (ρ.flags (n+2) = false → ρ.lists (u+n+n+j) = ρ.lists j) := by
  rw [recJoin,holds_append,Chain.edges_iff]
  constructor
  · rintro ⟨⟨_,taken⟩,arms⟩
    refine ⟨taken,?_⟩
    intro j lt
    exact (Chain.choose_iff (x := test (n+2) true) (y := test (n+2) false)).mp
      fun e m => arms e (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr lt,m⟩)
  · rintro ⟨taken,arms⟩
    refine ⟨⟨?_,taken⟩,?_⟩
    · change ρ.flags (n+2) = true ∨ ρ.flags (n+2) = false
      cases ρ.flags (n+2) <;> simp
    intro e m
    obtain ⟨j,mem,slot⟩ := List.mem_flatMap.mp m
    exact (Chain.choose_iff (ρ := ρ) (x := test (n+2) true) (y := test (n+2) false)
      (old := j) (new := u+n+j) (dst := u+n+n+j)).mpr
      (arms j (List.mem_range.mp mem)) e slot

private def baseCase (ns : List Nat) (u : Nat) : Env where
  lists j := zeros (size ns (if j < ns.length then j else j-(u+ns.length+ns.length)))

theorem rec_exit (q : Shape) (l : Nat) (p : Piece) : ∃ τ, Holds τ (recExit q l p) := by
  let τ := baseCase q.sizes p.next.base
  refine ⟨τ,?_⟩
  rw [recExit,holds_append,holds_append,entry_iff,Cross.holds_one,rec_join_iff]
  refine ⟨⟨⟨?_,?_,?_,?_⟩,rfl⟩,fun h => False.elim (Bool.false_ne_true h),?_⟩
  · intro j lt
    simp only [τ,baseCase,Nat.zero_add,if_pos lt]
    exact array_zero _
  · change Word 64 0
    unfold Word; decide
  · change Word 8 0
    unfold Word; decide
  · exact Int.natCast_nonneg _
  intro j lt
  refine ⟨fun h => False.elim (Bool.false_ne_true h),fun _ => ?_⟩
  simp only [τ,baseCase,if_neg (show ¬ p.next.base+q.sizes.length+q.sizes.length+j <
    q.sizes.length by omega),if_pos lt,Nat.add_sub_cancel_left]

end Makoto.S1.Forest
