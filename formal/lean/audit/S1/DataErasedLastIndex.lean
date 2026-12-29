import DataErasedPatterns

/-! If the last byte was written at w + k using a checked unsigned
    index, the prefix ending at w + (k + 1) fits in the updated slice.
    Each equality and the actual index bound must be in the context. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Subrange
open Schema Interleaved.Table.Shapes
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

def afterWrite (w offset index old byte fresh : Term) (k : Int) : Interleaved.Table.Shapes.Pattern :=
  let last := Term.bin .add w (.int k)
  let upper := Term.bin .add w (.int (k+1))
  ⟨[offset.eq last,index.eq offset,index.range .Usize,index.lt (.len old),
    fresh.eq (.set false old index byte)],
    .allOf [.le (.int 0) (.int 0),.le (.int 0) upper,upper.le (.len fresh)],[]⟩

theorem unchanged (xs : List Image) (i : Int) (d : Image) :
    (replace xs i d).length = xs.length := by
  unfold replace
  split <;> simp

variable [Meaning] {p : Program} {g : Obligation}

theorem fitsAfterWrite (w offset index old byte fresh : Term) (k : Int) :
    (afterWrite w offset index old byte fresh k).Valid := by
  intro p ρ _ facts
  simp only [afterWrite,List.forall_mem_cons,Term.holdsEq,Term.range,Term.holdsAnd,
    Term.holdsLt,Term.holdsLe,Term.valLen,Term.valInt,Image.numInt,Term.valSet,Term.valBin,numeric] at facts
  obtain ⟨delta,same,⟨lo,_⟩,hi,store,_⟩ := facts
  rw [same,delta] at lo hi
  simp only [Image.numInt] at lo hi
  change (0 : Int) ≤ _ at lo
  simp [afterWrite,Term.allOf,Term.valBin,store,Image.children,unchanged,numeric]
  simp [Image.children] at hi
  omega

def accepts (g : Obligation) :=
  let v := Interleaved.Table.Shapes.slot g
  decide (g.cls = .specWf) &&
    (afterWrite (v 6) (v 18) (v 19) (v 17) (v 22) (v 23) 2).applies g

theorem valid (ok : accepts g = true) : g.Valid p :=
  Pattern.sound (fitsAfterWrite _ _ _ _ _ _ _) (Bool.and_eq_true_iff.mp ok).2

open Interleaved.Table

def remaining (rows : Rows) : Rows :=
  rows.map fun item => (item.1,item.2.filter fun g => !accepts g)

theorem complete {rows : Rows} (rest : All p (remaining rows)) : All p rows := by
  intro item mem goal inside
  cases check : accepts goal with
  | true => exact valid check
  | false =>
    exact rest _ (List.mem_map_of_mem (f := fun row => (row.1,row.2.filter fun g => !accepts g)) mem)
      goal (List.mem_filter.mpr ⟨inside,by simp [check]⟩)

#print axioms complete
#print axioms unchanged
#print axioms fitsAfterWrite
#print axioms valid
end Makoto.S1.Raw.Full.Goal.Erased.Subrange
