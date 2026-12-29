import HostPortRows
import HostIntegerEntry

namespace Makoto.S1.HostLive.StaticFlow.PortRows
open Schema Raw Full Goal IntegerEntry
set_option autoImplicit false

def entries (p : Schema.Program) :=
  verify p && nullary p 8 .U16 && nullary p 9 .U64

def entriesBytes (bs : List UInt8) := (WindowRows.decode bs).any entries

theorem entriesChecked {bs : List UInt8} (ok : entriesBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧ Bundle p ∧
      nullary p 8 .U16 = true ∧ nullary p 9 .U64 = true := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨both,limit⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨rows,listen⟩ := Bool.and_eq_true_iff.mp both
  have accepted : verifyBytes bs = true := (Option.any_eq_true ..).mpr ⟨p,read,rows⟩
  obtain ⟨q,decoded,repr,bundle⟩ := checked accepted
  have eq : WindowRows.decode bs = some q := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using decoded
  rw [read] at eq
  cases eq
  exact ⟨p,decoded,repr,bundle,listen,limit⟩

#print axioms entriesChecked

end Makoto.S1.HostLive.StaticFlow.PortRows
