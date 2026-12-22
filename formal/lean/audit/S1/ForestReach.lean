import ForestSkip

/-! Test a single allocation after any feasible branch history. Fresh
binder ordinals in an else arm start at the fork; the joined valuation
instead reserves space for the variables from both arms. -/
namespace Makoto.S1.Forest
open Projection
open Cross (Vars Facts test)
open Multi (Cell Fills fills_cons fills_append bit)
open Chain (pick)

def Reach (ns : List Nat) (i k : Nat) (s : Cursor) (hs : Facts) :=
  ∀ xs, ∃ ρ, Fills ρ s.base xs ∧ ρ.ints i = ↑k ∧ ρ.ints (ns.length+1) = 0 ∧
    Zero ρ ns s.root ∧ ∀ u ≥ s.base, Holds (pick ρ u) hs

variable {ns : List Nat} {s w : Cursor} {i k t : Nat} {c : Code}
  {p : Piece} {hs : Facts} {vs : Vars} {flag : Bool}

theorem Reach.after (pre : Reach ns i k s hs) (skip : CanSkip ns i k s p) :
    Reach ns i k p.next (hs ++ p.facts) := by
  obtain ⟨xs,width,tr⟩ := skip
  intro ys
  obtain ⟨ρ,lay,idx,x,zero,ready⟩ := pre (xs ++ ys)
  obtain ⟨l,r⟩ := fills_append.mp lay
  rw [width] at r
  refine ⟨ρ,r,idx,x,(tr ρ p.next.base (Nat.le_refl _) idx zero l).2,?_⟩
  intro u later
  exact holds_append.mpr ⟨ready u (by omega),(tr ρ u later idx zero l).1⟩

theorem Reach.arm (pre : Reach ns i k s hs)
    (base : w.base = s.base+1) (roots : w.root = s.root) (taken : decide (k < t) = flag) :
    Reach ns i k w (hs ++ [Multi.guardFact s.base i t,test s.base flag]) := by
  intro xs
  obtain ⟨ρ,lay,idx,x,zero,ready⟩ := pre (bit flag :: xs)
  obtain ⟨f,r⟩ := fills_cons.mp lay
  rw [← base] at r
  refine ⟨ρ,r,idx,x,roots.symm ▸ zero,?_⟩
  intro u later
  refine holds_append.mpr ⟨ready u (by omega),?_⟩
  have ok : ρ.flags s.base = flag := f.2.1
  simp [holds_cons,holds_nil,Multi.guardFact,test,E.eval,pick,idx,ok,taken]

theorem Code.necessary (ord : c.Bounded ns.length)
    (good : Valid ((c.gen ns.length i s).emit vs hs))
    (pre : Reach ns i k s hs) : c.Fits ns k := by
  induction c generalizing s vs hs with
  | done => trivial
  | call g more ih =>
    obtain ⟨ok,b⟩ := ord
    obtain ⟨check,rest⟩ := ArrayCall.valid_append.mp good
    obtain ⟨ρ,lay,idx,x,zero,ready⟩ := pre (g.probe k)
    exact ⟨rows_necessary ok check (ready _ (Nat.le_refl _)) idx x zero.lengths lay,
      ih b rest (pre.after (single_skip ok))⟩
  | branch cap y z more left right cont =>
    obtain ⟨_,byes,bno,bmore⟩ := ord
    rw [gen] at good
    obtain ⟨arms,rest⟩ := ArrayCall.valid_append.mp good
    obtain ⟨yes,no⟩ := ArrayCall.valid_append.mp arms
    constructor
    · split
      · rename_i lt
        exact left byes yes (pre.arm rfl rfl (decide_eq_true lt))
      · rename_i ge
        exact right bno no (pre.arm rfl rfl (decide_eq_false ge))
    · exact cont bmore rest (pre.after (join_skip (Code.skip byes) (Code.skip bno)))

end Makoto.S1.Forest
