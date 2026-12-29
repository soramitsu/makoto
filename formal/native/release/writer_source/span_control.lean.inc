import EncoderSpan
namespace Norito.Release.EncoderSpanControl
open MakotoPkg.m_encoder MakotoPkg.m_payload
def before : T_Writer := ⟨.v_Compact,1,0,false,false,0⟩

def write_fieldAfter : T_Writer := {before with f_pos:=1, f_compact_length:=true}
theorem write_fieldMarker : EncoderSpan.signed false before write_fieldAfter [0] [0] ∧
    ¬sf_write_state before write_fieldAfter [0] [0] FIELD_CHANGED := by
  simp [EncoderSpan.signed,sf_write_state,sf_wrote,before,write_fieldAfter,Makoto.Seq.len]


def write_bytesAfter : T_Writer := {before with f_pos:=1, f_compact_length:=false}
theorem write_bytesMarker : EncoderSpan.signed true before write_bytesAfter [0] [0] ∧
    ¬sf_write_state before write_bytesAfter [0] [0] BYTES_CHANGED := by
  simp [EncoderSpan.signed,sf_write_state,sf_wrote,before,write_bytesAfter,Makoto.Seq.len]


open EncoderSpan.Machine

def changed (bytes : Bool) (pc word : Nat) (layout : Fin 3) (ok : Bool) :=
  execute ((raw bytes).setIfInBounds (pc/4) word) (base bytes) layout ok 48 (base bytes)
    {failed:=false, marked:=false}

-- Flipping CSET EQ/NE changes a well-formed call's compact mode on each public entry.
theorem fieldMode : changed false 0x3c 0x1a9f17e2 1 true ≠ run false 1 false false true := by decide +kernel
theorem bytesMode : changed true 0x3c 0x1a9f07e2 2 true ≠ run true 2 false false true := by decide +kernel
-- A BL to itself cannot return a span result from the validated callee.
theorem wrongTarget : changed true 0x4c 0x94000000 0 false = none := by decide +kernel
-- Replacing the output cursor store with a harmless MOV leaves the caller cursor behind.
theorem lostCursor : changed false 0x58 0x52800028 0 true ≠ run false 0 false false true := by decide +kernel

end Norito.Release.EncoderSpanControl