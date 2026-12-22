import ChainProbe

/-! Use each pair of bound rows before assuming the corresponding
alias facts. Reaching the end with no allocations also tests descent. -/
namespace Makoto.S1.Chain
open Projection
open Cross (Vars Facts test someTest lengthEq array less asNum dec rank bounds part required)

open Multi (Fills fills_append)

variable {ρ : Env} {g : Call} {s : Cursor} {sizes : Nat → Nat} {gs : List Call}
  {vs : Vars} {hs : Facts} {k i r a hi j : Nat}

theorem range_probe (small : k < 2^64) (fits : hi < 2^64)
    (good : Valid (tests j i r hi vs hs)) (pre : Holds ρ hs) (idx : ρ.ints i = ↑k)
    (lo : ρ.ints a = ↑k) (up : ρ.ints (a+1) = ↑hi) :
    Holds ρ (bounds r a (.iv i) (.num hi)) := by
  obtain ⟨low,high⟩ := tests_iff.mp good ρ pre
  rw [Cross.bounds_iff]
  simp only [E.eval,Word]
  omega

theorem need_probe (idx : ρ.ints i = ↑k) (checked : Holds ρ (bounds r a (.iv i) (.num hi)))
    (need : (required r a).eval ρ 0) : k+1 ≤ hi ∧ hi ≤ (ρ.lists r).length := by
  obtain ⟨⟨lo,w⟩,⟨up,_⟩,_,size⟩ := Cross.bounds_iff.mp checked
  have := (Cross.required_iff w.1 size).mp need
  simp only [E.eval] at lo up
  omega

theorem rows_fit (bound : g.Bounded) (small : k < 2^64) (good : Valid (s.rows g vs hs))
    (pre : Holds (pick ρ s.base) hs) (x : ρ.ints 4 = 0) (idx : ρ.ints s.idx = ↑k)
    (roots : Zero ρ sizes s.root) (lay : Slots ρ sizes s g k) : g.Fits sizes (k+1) := by
  simp only [Cursor.rows,ArrayCall.valid_append,valid_cons,valid_nil,and_true] at good
  obtain ⟨⟨⟨ra,rb⟩,rc⟩,na,nb,nc⟩ := good
  obtain ⟨⟨oa,ob,oc,_⟩,sa,sb,sc⟩ := bound
  have start := holds_append.mpr ⟨pre,granted x lay.box⟩
  have a := range_probe (a := s.base+3) small sa ra start idx lay.loA lay.hiA
  have ab := holds_append.mpr ⟨start,a⟩
  have b := range_probe (a := s.base+5) small sb rb ab idx lay.loB lay.hiB
  have c := range_probe (a := s.base+7) small sc rc (holds_append.mpr ⟨ab,b⟩) idx lay.loC lay.hiC
  have ready := holds_append.mpr ⟨start,holds_append.mpr ⟨holds_append.mpr ⟨a,b⟩,c⟩⟩
  unfold Call.Fits
  rw [← roots.lengths _ oa,← roots.lengths _ ob,← roots.lengths _ oc]
  have same : (pick ρ s.base).ints s.idx = ↑k := idx
  exact ⟨need_probe (ρ := pick ρ s.base) same a (na _ ready),need_probe (ρ := pick ρ s.base) same b (nb _ ready),
    need_probe (ρ := pick ρ s.base) same c (nc _ ready)⟩

def probe (sizes : Nat → Nat) (k : Nat) (gs : List Call) := gs.flatMap (cells sizes k)

theorem probes (bound : ∀ g ∈ gs, g.Bounded) (small : k < 2^64)
    (good : Valid (emit s gs vs hs)) (pre : ∀ u, s.base ≤ u → Holds (pick ρ u) hs)
    (x : ρ.ints 4 = 0) (idx : ρ.ints s.idx = ↑k) (roots : Zero ρ sizes s.root)
    (layout : Fills ρ s.base (probe sizes k gs)) :
    (∀ g ∈ gs, g.Fits sizes (k+1)) ∧ ∃ u, Holds (pick ρ u) (hs ++ traceFacts s gs) := by
  induction gs generalizing s vs hs with
  | nil => exact ⟨by simp,s.base,holds_append.mpr ⟨pre _ (Nat.le_refl _),holds_nil _⟩⟩
  | cons g gs ih =>
    simp only [List.forall_mem_cons] at bound ⊢
    obtain ⟨rows,tail⟩ := ArrayCall.valid_append.mp good
    rw [probe,List.flatMap_cons] at layout
    obtain ⟨one,rest⟩ := fills_append.mp layout
    have lay := slots one
    have width : (cells sizes k g).length = 15 := by unfold cells; split <;> rfl
    rw [width] at rest
    have next (u : Nat) (le : s.base+15 ≤ u) := skipped le bound.1.1 roots lay
    have more (u : Nat) (le : (s.next g).base ≤ u) :=
      holds_append.mpr ⟨pre u (Nat.le_trans (Nat.le_add_right _ 15) le),(next u le).1⟩
    obtain ⟨fit,u,last⟩ := ih bound.2 tail more idx (next _ (Nat.le_refl _)).2 rest
    refine ⟨⟨rows_fit bound.1 small rows (pre _ (Nat.le_refl _)) x idx roots lay,fit⟩,u,?_⟩
    rw [traceFacts,← List.append_assoc]
    exact last

end Makoto.S1.Chain
