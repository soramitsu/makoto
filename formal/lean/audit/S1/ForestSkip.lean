import ForestProbe

/-! Construct valuations for all binders of an arbitrary prefix. Earlier
allocations fail, so no range condition can prevent a later probe.
The remaining binders can still be assigned freely. -/
namespace Makoto.S1.Forest
open Projection
open Multi (Cell Fills fills_cons fills_append zeros scalar bit)
open Chain (pick)

def blanks (ns js : List Nat) : List Cell :=
  js.map fun j => {bytes := zeros (size ns j)}

variable {ρ : Env} {ns js : List Nat} {s : Cursor} {i u j k t : Nat} {g : Call}
  {a b d : Piece} {c : Code}

private theorem lookup (h : j ∈ js) : js[js.idxOf j]? = some j := by
  induction js with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : j = x
    · simp [eq]
    · simp [List.idxOf_cons,show (x == j) = false by simp [Ne.symm eq],ih (by simpa [eq] using h)]

theorem blanks_at (h : Fills ρ u (blanks ns js)) (mem : j ∈ js) :
    ρ.lists (u + js.idxOf j) = zeros (size ns j) := by
  have read := h (js.idxOf j) {bytes := zeros (size ns j)}
    (by simp only [blanks,List.getElem?_map,lookup mem]; rfl)
  exact read.2.2

def CanSkip (ns : List Nat) (i k : Nat) (s : Cursor) (p : Piece) :=
  ∃ xs : List Cell, s.base + xs.length = p.next.base ∧
    ∀ (ρ : Env) (u : Nat), p.next.base ≤ u → ρ.ints i = ↑k →
      Zero ρ ns s.root → Fills ρ s.base xs →
      Holds (pick ρ u) p.facts ∧ Zero ρ ns p.next.root

theorem CanSkip.seq (h : CanSkip ns i k s a) (tail : CanSkip ns i k a.next b) :
    CanSkip ns i k s (a.seq b) := by
  obtain ⟨xs,width,f⟩ := h
  obtain ⟨ys,len,t⟩ := tail
  refine ⟨xs ++ ys,by simp only [List.length_append,← Nat.add_assoc,width,len,Piece.seq],?_⟩
  intro τ v after idx roots lay
  obtain ⟨l,r⟩ := fills_append.mp lay
  rw [width] at r
  change b.next.base ≤ v at after
  obtain ⟨prefix₀,out⟩ := f τ v (by omega) idx roots l
  obtain ⟨more,last⟩ := t τ v after idx out r
  exact ⟨holds_append.mpr ⟨prefix₀,more⟩,last⟩

theorem single_skip (ok : g.Bounded ns.length) : CanSkip ns i k s (s.single ns.length i g) := by
  let x := size ns g.a.root
  let y := size ns g.c.root
  let pair := if g.a.root < g.c.root then Multi.arrays x y else Multi.arrays y x
  refine ⟨List.replicate 19 (scalar 0) ++ pair,?_,?_⟩
  · simp only [List.length_append,List.length_replicate,pair]
    split <;> rfl
  intro τ v after _ roots lay
  change s.base+21 ≤ v at after
  have e : (pick τ v).options s.base = none := by
    simp [pick]; omega
  have off : (pick τ v).options (s.base+1) = none := by
    simp [pick]; omega
  have slots := (fills_append.mp lay).2
  rw [List.length_replicate] at slots
  have pairOk : τ.lists (g.left (s.base+19)) = zeros x ∧
      τ.lists (g.right (s.base+19)) = zeros y := by
    unfold pair at slots
    split at slots
    · rename_i h
      simpa [Call.left,Call.right,h,Multi.Zero] using slots.zero
    · rename_i h
      simpa [Call.left,Call.right,h,Multi.Zero,and_comm] using slots.zero
  obtain ⟨a,c⟩ := pairOk
  constructor
  · apply after_iff.mpr
    refine ⟨⟨?_,fun on => False.elim (on off)⟩,?_,?_⟩
    · simp [Cursor.alloc,holds_cons,holds_nil,E.eval,e,off]
    · exact ⟨fun on => False.elim (on off),fun _ => a.trans (roots _ ok.1.1).symm⟩
    · exact ⟨fun on => False.elim (on off),fun _ => c.trans (roots _ ok.2.2.1.1).symm⟩
  · intro j hj
    simp only [Cursor.single,Cursor.step]
    split
    · subst j; exact a
    split
    · subst j; exact c
    exact roots _ hj

theorem join_skip (left : CanSkip ns i k s.enter a)
    (right : CanSkip ns i k {a.next with root := s.root} d) :
    CanSkip ns i k s (s.join i t (modified ns.length a.next d.next) a b d) := by
  let ids := modified ns.length a.next d.next
  obtain ⟨xs,width,f⟩ := left
  obtain ⟨ys,len,h⟩ := right
  change s.base+1+xs.length = a.next.base at width
  change a.next.base+ys.length = d.next.base at len
  refine ⟨bit (decide (k < t)) :: (xs ++ ys ++ blanks ns ids),?_,?_⟩
  · change _ = d.next.base + ids.length
    simp only [List.length_cons,List.length_append,blanks,List.length_map]
    omega
  intro τ v after idx roots lay
  change d.next.base + ids.length ≤ v at after
  obtain ⟨flag,arms⟩ := fills_cons.mp lay
  obtain ⟨both,slots⟩ := fills_append.mp arms
  rw [List.length_append,← Nat.add_assoc,width,len] at slots
  obtain ⟨one,two⟩ := fills_append.mp both
  rw [width] at two
  obtain ⟨yes,y⟩ := f τ v (by omega) idx roots one
  obtain ⟨no,z⟩ := h τ v (by omega) idx roots two
  constructor
  · apply join_iff.mpr
    refine ⟨?_,fun _ => yes,fun _ => no,choices_iff.mpr ?_⟩
    · change τ.flags s.base = decide (τ.ints i < ↑t)
      simpa [idx,bit] using flag.2.1
    intro j mem
    have hj : j < ns.length := List.mem_range.mp (List.mem_filter.mp mem).1
    exact ⟨fun _ => (blanks_at slots mem).trans (y j hj).symm,
      fun _ => (blanks_at slots mem).trans (z j hj).symm⟩
  · intro j hj
    simp only [Cursor.join,merge]
    split
    · exact blanks_at slots (by assumption)
    · exact y j hj

theorem Code.skip (ok : c.Bounded ns.length) : CanSkip ns i k s (c.gen ns.length i s) := by
  induction c generalizing s with
  | done => exact ⟨[],rfl,fun τ _ _ _ roots _ => ⟨holds_nil _,roots⟩⟩
  | call g more ih =>
    obtain ⟨ord,b⟩ := ok
    exact (single_skip ord).seq (ih b)
  | branch cap y z more left right cont =>
    obtain ⟨_,byes,bno,bmore⟩ := ok
    rw [gen]
    exact (join_skip (left byes) (right bno)).seq (cont bmore)

end Makoto.S1.Forest
