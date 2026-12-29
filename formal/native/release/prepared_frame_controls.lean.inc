import PreparedFrame
namespace Norito.Release.PreparedFrame.Controls
open HeaderContract
def pre : List Byte := List.replicate 40 0
def schema : List Byte := List.replicate 16 0
def wire (data : List Byte) := FrameSuccess.completed pre data [] schema .v_Compact 2
theorem changedPayload : atByte (wire [1,0x41]) 31 ≠ atByte (wire [1,0x42]) 31 := by decide +kernel
theorem copyLengthPrefix : atByte (wire [1,0x41]) 40 = 1 ∧ atByte (wire [1,0x41]) 41 = 0x41 := by decide +kernel
/-- Store the test length in the eight physical length bytes of the owned object. -/
def input (used : Nat) : SpanHeap.Heap := fun address =>
  if 65536 ≤ address ∧ address < 65544 then
    BitVec.ofNat 8 (used / 256^(address-65536))
  else 0x5a

def req (cap alignment : SpanHeap.W) : Request := ⟨70000,cap,0,alignment,800000,900000,900016⟩

theorem empty : admitted (req 41 1) (input 0) ∧ ¬ admitted (req 40 1) (input 0) := by decide +kernel
theorem twoDigits : admitted (req 168 1) (input 127) ∧ admitted (req 170 1) (input 128) ∧
    ¬ admitted (req 169 1) (input 128) := by decide +kernel
theorem threeDigits : admitted (req 16425 1) (input 16383) ∧ admitted (req 16427 1) (input 16384) ∧
    ¬ admitted (req 16426 1) (input 16384) := by decide +kernel
theorem maximumText : admitted (req 65578 1) (input 65535) ∧ ¬ admitted (req 65578 1) (input 65536) := by decide +kernel
theorem alignment : admitted (req 49 16) (input 0) ∧ ¬ admitted (req 48 16) (input 0) ∧
    ¬ admitted (req 128 3) (input 0) ∧ ¬ admitted (req 128 0) (input 0) := by decide +kernel
theorem overflowingLength : ¬ admitted (req 128 1) (input 18446744073709551615) := by decide +kernel
theorem emptyWire : sourceData (req 41 1) (input 0) = [0] := by decide +kernel
theorem prefix128 : (sourceData (req 170 1) (input 128)).take 3 = [0x80,0x01,0x5a] := by decide +kernel
end Norito.Release.PreparedFrame.Controls
