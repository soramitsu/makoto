import DataFuelPairData

/-! A symbolic byte permits the same execution proof for every
    successful read. The value stored after SubWrap is precisely
    the difference modulo 256, including negative differences. -/
namespace Makoto.S1.Raw.Full.Goal.PairRows.Reader
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

def valueOf (x : UInt8) : Int := x.toNat

def difference (x y : Int) : Int := (x-y) % 256

def prepend (x : Option UInt8) (tail : Calls.Oracle) : Calls.Oracle
  | 0 => x
  | n+1 => tail n

def result : Calls.Result → Option (Value × Calls.Oracle)
  | .success out => some (out.value,out.memory.input)
  | .rejected .. => none

def answer (x y : Option UInt8) : Value :=
  number (difference (valueOf (x.getD 23)) (valueOf (y.getD 7))) .U8

def runReader (input : Calls.Oracle) : Calls.Result :=
  Calls.streamedEntry core 6 [] ⟨32,2⟩ 128 input

theorem received (x : UInt8) :
    Calls.byteValue (some x) = .node .some [.node (.number (valueOf x) .U8) []] := rfl

theorem fitsIn (x : UInt8) : Data.inRange .U8 (valueOf x) = true := by
  have bound := x.toNat_lt
  simp [Data.inRange,Data.signed,Data.bits,valueOf]
  omega

theorem subtract (x y : Int) :
    arith false 8 .SubWrap x y = .ok (difference x y) := by
  simp [arith,wrap,difference]

theorem fitsOut (x y : Int) : Data.inRange .U8 (difference x y) = true := by
  simp [Data.inRange,Data.signed,Data.bits,difference]
  omega

#print axioms subtract
#print axioms fitsOut
end Makoto.S1.Raw.Full.Goal.PairRows.Reader
