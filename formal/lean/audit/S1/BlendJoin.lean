import BlendCells

/-! Track the selected arm's reaching definition through joins. -/
namespace Makoto.S1.Blend
open Projection
open Forest (Cursor Piece modified)

variable {ρ : Env} {s : Cursor} {c : Code} {ns : List Nat}
  {n nf i j k d : Nat} {p : Test} {hist : List Test}

theorem Code.off_high (ord : c.Bounded n nf) (hi : n ≤ j) : c.writes j = false := by
  induction c with
  | done => rfl
  | call g more ih =>
    have := ord.1.1.1
    have := ord.1.2.2.1.1
    simp [writes,ih ord.2,show g.a.root ≠ j by omega,show g.c.root ≠ j by omega]
  | loop _ _ _ _ _ inner tail =>
    simp [writes,inner ord.2.2.1,tail ord.2.2.2]
  | branch _ _ _ _ _ _ yes no tail =>
    obtain ⟨_,_,_,_,y,z,m⟩ := ord
    simp [writes,yes y,no z,tail m]

theorem Cells.join {y z w : Piece} {t : Nat}
    (eq : ns.length ≤ p.r → y.next.root p.r = w.next.root p.r)
    (yes : Holds ρ y.facts → Cells ρ y.next.root [p])
    (no : Holds ρ w.facts → Cells ρ w.next.root [p])
    (facts : Holds ρ (s.join i t (modified ns.length y.next w.next) y z w).facts) :
    Cells ρ (Forest.merge (modified ns.length y.next w.next) y.next w.next).root [p] := by
  obtain ⟨_,fy,fn,arms⟩ := Forest.join_iff.mp facts
  intro b mem
  have same := List.mem_singleton.mp mem
  subst b
  simp only [Forest.merge]
  split
  · rename_i hit
    have h := Forest.choices_iff.mp arms _ hit
    cases flag : ρ.flags s.base with
    | true => rw [h.1 flag]; exact yes (fy flag) _ List.mem_cons_self
    | false => rw [h.2 flag]; exact no (fn flag) _ List.mem_cons_self
  · rename_i miss
    have agree : y.next.root p.r = w.next.root p.r := by
      by_cases small : p.r < ns.length
      · simpa [modified,small] using miss
      exact eq (by omega)
    cases flag : ρ.flags s.base with
    | true => exact yes (fy flag) _ List.mem_cons_self
    | false => rw [agree]; exact no (fn flag) _ List.mem_cons_self

theorem Code.preserves (ord : c.Bounded ns.length nf)
    (keep : c.keeps k p = true) (idx : ρ.ints i = ↑k)
    (seen : Cells ρ s.root [p]) (facts : Holds ρ (c.gen ns i d s).facts) :
    Cells ρ (c.gen ns i d s).next.root [p] := by
  induction c generalizing d s with
  | done => exact seen
  | call g more ih =>
    rw [keeps,Bool.and_eq_true] at keep
    obtain ⟨first,rest⟩ := holds_append.mp facts
    apply ih ord.2 keep.2 _ rest
    simpa [across,keep.1] using seen.call idx first
  | loop b cap f body more _ tail =>
    rw [keeps,Bool.and_eq_true,Bool.not_eq_true'] at keep
    apply tail ord.2.2.2 keep.2 _ (holds_append.mp facts).2
    intro a mem
    have same := List.mem_singleton.mp mem
    subst a
    simp only [Cut.outside,Dispatch.Cut.root,mem_cuts,keep.1,Bool.false_eq_true,and_false,if_false]
    exact seen _ List.mem_cons_self
  | branch r o t y z more left right tail =>
    obtain ⟨_,_,_,_,byes,bno,bmore⟩ := ord
    simp only [keeps,Bool.and_eq_true] at keep
    rw [gen] at facts ⊢
    obtain ⟨join,rest⟩ := holds_append.mp (holds_append.mp facts).2
    apply tail bmore keep.2 _ rest
    refine Cells.join (ns := ns) ?_ (fun h => left byes keep.1.1 seen h)
      (fun h => right bno keep.1.2 seen h) join
    intro hi
    rw [stable (off_high byes hi),stable (off_high bno hi)]
    rfl

end Makoto.S1.Blend
