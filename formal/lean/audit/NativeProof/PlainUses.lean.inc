import PlainAccess

/-!
A search checks the selected bucket header and all 48-byte entry
bounds even when equality returns on a length difference. A read of
the query must use the original query cell. A read of the stored key
must use the first 24 bytes of the right entry, and both kinds of read
must return the byte at the stated offset in the current allocation.
-/
namespace NativeProof.PlainUses
open PlainTrace (Frame Cell Sample Checked)
open PlainPlan (Row)
open PlainAccess (Source Loaded)
open Arena (State Good)
open PlainLayout (base)

def Image (s : State) (p : Nat) (d : Cell) : Prop :=
  PlainEdit.translate (base s) (TableABI.pack p d.len d.cap) = TableABI.pack d.ptr d.len d.cap

structure Search (s : State) (r : Row) (f : Frame) : Prop where
  good : Good s
  checked : Checked s r f
  selected : f.table ≤ f.selected.addr ∧ f.selected.addr + 24 ≤ f.table + 96 ∧
    f.table + 96 ≤ 2^64
  query : Image s r.query f.query
  probe : ∀ (k j p : Nat), r.uses[k]? = some (.probe j p) →
    ∃ d : Cell, f.data[k]? = some (.probe f.selected.ptr r.len r.cap j d) ∧
      Source s r f (some j) p d ∧ Image s p d
  read : ∀ (k : Nat) (pos : Option Nat) (p j : Nat) (byte : Int), r.uses[k]? = some (.read pos p j byte) →
    ∃ d : Cell, f.data[k]? = some (.read d j byte) ∧ Source s r f pos p d ∧
      Image s p d ∧ Loaded s p d j byte

theorem search {s : State} {r : Row} {f : Frame} (ok : Good s) (checked : Checked s r f) :
    Search s r f := by
  have table := checked.1
  have header := checked.2.2.2.1
  have query := checked.2.2.2.2.1
  refine ⟨ok, checked, ?_, PlainAccess.words ok query,
    fun _ _ _ => PlainAccess.probe ok checked, fun _ _ _ _ _ => PlainAccess.read ok checked⟩
  obtain ⟨slot, atCell, _⟩ := header
  have bound := table.2.2.1
  omega

-- Three checks that do not follow from the byte returned by an
-- accessor. Reject the wrong operand even if its data are identical,
-- a copied query with the same pointer, and a changed high length bit.
private def s : State := ⟨29, [⟨11, 384, 1⟩, ⟨29, 768, 1⟩, ⟨28, 1152, 384⟩]⟩
private def q : Cell := ⟨5000, 768, 1, 1⟩
private def stored : Cell := ⟨1152, 384, 1, 1⟩
private def uses : List PlainPlan.Use :=
  [.read none 29 0 97, .probe 0 11, .read (some 0) 11 0 97, .read none 29 0 97]
private def r : Row := ⟨1, 29, 28, 5, 8, [(29, 1)], uses⟩
private def f : Frame :=
  ⟨4096, q, ⟨4120, 1152, 5, 8⟩, [1, 1, 1, 1, 1],
    [.read q 0 97, .probe 1152 5 8 0 stored, .read stored 0 97, .read q 0 97]⟩

private def matchesFrame (state : State) (row : Row) (sample : Frame) :=
  decide (Checked state row sample)

theorem controls :
    matchesFrame s r f = true ∧
    matchesFrame s r {f with data := f.data.set 2 (.read q 0 97)} = false ∧
    matchesFrame s r {f with data := f.data.set 0 (.read {q with addr := 5024} 0 97)} = false ∧
    matchesFrame s r {f with data := f.data.set 2 (.read {stored with len := 2^32+1} 0 97)} = false ∧
    matchesFrame s r {f with data := f.data.set 1 (.probe 1152 5 8 1 stored)} = false ∧
    matchesFrame s r {f with data := f.data.take 3} = false ∧
    matchesFrame s r {f with ticks := [1, 1, 1, 2, 2]} = false ∧
    matchesFrame s r {f with selected := {f.selected with addr := 4144}} = false := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``search
  checkNativeProofAxioms ``controls

end NativeProof.PlainUses
