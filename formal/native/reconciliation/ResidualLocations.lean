import ResidualArguments
import ResidualPhysicalAddresses

/-! Use the incoming X registers, final descriptor pointer, ledger
and SP from the byte reader to instantiate the addressed graph. -/
namespace NiuePay.A64.Residual.Arguments
open NiuePay.Batch Bytes
set_option autoImplicit false
set_option maxHeartbeats 4000000

def layout (x vec : Registers) (sp last : Word) (a : Inputs) : Physical.Layout :=
  ⟨x, vec, last, BitVec.ofNat 64 (sp.toNat - 544), a.bases⟩

variable {m : Memory} {x : Registers} {sp last : Word} {a : Inputs} {s : Totals}

theorem placement (abi : Convention m x sp last a) (record : Stores.RecordAt m (x 0) s)
    (vec : Registers) :
    let l := layout x vec sp last a
    Physical.Fits l ∧ Physical.slot l.bottom 68 = sp := by
  intro l
  have low := abi.low
  have high := abi.high
  have align := abi.aligned
  have bottom : l.bottom.toNat = sp.toNat - 544 := by
    change (BitVec.ofNat 64 (sp.toNat - 544)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have fit : Physical.Fits l := by
    constructor
    · intro c hc
      exact ⟨(abi.span c hc).1, (abi.span c hc).2.1⟩
    · exact ⟨record.aligned, record.fit⟩
    · unfold Physical.fitsSlots
      rw [bottom]
      constructor <;> omega
    · rw [bottom]
      omega
  refine ⟨fit, ?_⟩
  rw [← BitVec.toNat_inj, ((Physical.locations l fit).1 68 (by decide)).1, bottom]
  omega

#print axioms placement
end NiuePay.A64.Residual.Arguments
