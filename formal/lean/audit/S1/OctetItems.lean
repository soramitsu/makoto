import DataCertSteps

/-! The questions and exact signed rows of the two public obligations.
    The proof regenerates these data from Core before invoking the checker. -/
namespace Makoto.S1.Raw.Full.Goal.Cert.Octet
open NativeProof
set_option autoImplicit false

def matrix0_0 : EvidenceReplay.Matrix :=
  [[0,0,1,0,0,0],
   [0,0,0,1,0,-1],
   [0,0,0,-1,0,1],
   [255,0,0,-1,0,0],
   [0,0,0,1,0,0],
   [0,0,0,-1,0,0],
   [255,-1,0,0,0,0],
   [-255,1,0,0,0,0],
   [18446744073709551615,-1,0,0,0,0],
   [0,1,0,0,0,0],
   [-1,0,0,0,0,-1]]
def matrix0_1 : EvidenceReplay.Matrix :=
  [[0,0,1,0,0,0],
   [0,0,0,1,0,-1],
   [0,0,0,-1,0,1],
   [255,0,0,-1,0,0],
   [0,0,0,1,0,0],
   [0,0,0,-1,0,0],
   [255,-1,0,0,0,0],
   [-255,1,0,0,0,0],
   [18446744073709551615,-1,0,0,0,0],
   [0,1,0,0,0,0],
   [0,0,0,0,0,1],
   [-1,0,0,0,0,1]]
/-- `main::boundary#s4.postcondition.1` -/
def item0 : Item := ⟨⟨[(3,.int),(4,.bool),(5,.int),(6,.int),(7,.int)],
  (.infixOp .imp (.infixOp .eq (.var 3) (.int 255)) (.infixOp .eq (.var 7) (.int 0))),
  [(.infixOp .and (.infixOp .le (.int 0) (.var 3)) (.infixOp .le (.var 3) (.int 18446744073709551615))),
   (.infixOp .or (.infixOp .eq (.var 3) (.int 255)) (.infixOp .eq (.var 3) (.int 256))),
   (.infixOp .eq (.var 4) (.app (.const "decide") [(.infixOp .eq (.var 3) (.int 255))])),
   (.infixOp .or (.infixOp .eq (.var 4) (.bool true)) (.infixOp .eq (.var 4) (.bool false))),
   (.infixOp .imp (.infixOp .eq (.var 4) (.bool true)) (.infixOp .eq (.var 5) (.int 0))),
   (.infixOp .imp (.infixOp .eq (.var 4) (.bool true)) (.infixOp .and (.infixOp .le (.int 0) (.var 5)) (.infixOp .le (.var 5) (.int 255)))),
   (.infixOp .imp (.infixOp .eq (.var 4) (.bool false)) (.infixOp .eq (.var 6) (.int 77))),
   (.infixOp .imp (.infixOp .eq (.var 4) (.bool false)) (.infixOp .and (.infixOp .le (.int 0) (.var 6)) (.infixOp .le (.var 6) (.int 255)))),
   (.infixOp .imp (.infixOp .eq (.var 4) (.bool true)) (.infixOp .eq (.var 7) (.var 5))),
   (.infixOp .imp (.infixOp .eq (.var 4) (.bool false)) (.infixOp .eq (.var 7) (.var 6)))]⟩,
  "main::boundary#s4.postcondition.1",Steps.unpack 32 0x65f4b48591031c67fa0d79a9e2e6b34a170d9325f070ee6dcd4adc5e0eb124a1,
  [[0,0,1,0,1,0,0,0,0,0,1],[0,1,0,0,0,1,0,0,0,0,0,1]],[matrix0_0,matrix0_1]⟩

def matrix1_0 : EvidenceReplay.Matrix :=
  [[256,-1,0,0,0,0],
   [-256,1,0,0,0,0],
   [18446744073709551615,-1,0,0,0,0],
   [0,1,0,0,0,0],
   [76,0,0,0,0,-1],
   [0,0,1,0,0,0],
   [0,0,0,1,0,-1],
   [0,0,0,-1,0,1],
   [255,0,0,-1,0,0],
   [0,0,0,1,0,0],
   [0,0,0,-1,0,0],
   [255,-1,0,0,0,0]]
def matrix1_1 : EvidenceReplay.Matrix :=
  [[256,-1,0,0,0,0],
   [-256,1,0,0,0,0],
   [18446744073709551615,-1,0,0,0,0],
   [0,1,0,0,0,0],
   [76,0,0,0,0,-1],
   [-1,0,-1,0,0,0],
   [0,0,0,0,1,-1],
   [0,0,0,0,-1,1],
   [255,0,0,0,-1,0],
   [0,0,0,0,1,0],
   [77,0,0,0,-1,0],
   [-77,0,0,0,1,0]]
def matrix1_2 : EvidenceReplay.Matrix :=
  [[256,-1,0,0,0,0],
   [-256,1,0,0,0,0],
   [18446744073709551615,-1,0,0,0,0],
   [0,1,0,0,0,0],
   [-77,0,0,0,0,1],
   [-78,0,0,0,0,1],
   [0,0,1,0,0,0],
   [0,0,0,1,0,-1],
   [0,0,0,-1,0,1],
   [255,0,0,-1,0,0],
   [0,0,0,1,0,0],
   [0,0,0,-1,0,0],
   [255,-1,0,0,0,0]]
def matrix1_3 : EvidenceReplay.Matrix :=
  [[256,-1,0,0,0,0],
   [-256,1,0,0,0,0],
   [18446744073709551615,-1,0,0,0,0],
   [0,1,0,0,0,0],
   [-77,0,0,0,0,1],
   [-78,0,0,0,0,1],
   [-1,0,-1,0,0,0],
   [0,0,0,0,1,-1],
   [0,0,0,0,-1,1],
   [255,0,0,0,-1,0],
   [0,0,0,0,1,0],
   [77,0,0,0,-1,0],
   [-77,0,0,0,1,0]]
/-- `main::boundary#s4.postcondition.2` -/
def item1 : Item := ⟨⟨[(3,.int),(4,.bool),(5,.int),(6,.int),(7,.int)],
  (.infixOp .imp (.infixOp .eq (.var 3) (.int 256)) (.infixOp .eq (.var 7) (.int 77))),
  [(.infixOp .and (.infixOp .le (.int 0) (.var 3)) (.infixOp .le (.var 3) (.int 18446744073709551615))),
   (.infixOp .or (.infixOp .eq (.var 3) (.int 255)) (.infixOp .eq (.var 3) (.int 256))),
   (.infixOp .eq (.var 4) (.app (.const "decide") [(.infixOp .eq (.var 3) (.int 255))])),
   (.infixOp .or (.infixOp .eq (.var 4) (.bool true)) (.infixOp .eq (.var 4) (.bool false))),
   (.infixOp .imp (.infixOp .eq (.var 4) (.bool true)) (.infixOp .eq (.var 5) (.int 0))),
   (.infixOp .imp (.infixOp .eq (.var 4) (.bool true)) (.infixOp .and (.infixOp .le (.int 0) (.var 5)) (.infixOp .le (.var 5) (.int 255)))),
   (.infixOp .imp (.infixOp .eq (.var 4) (.bool false)) (.infixOp .eq (.var 6) (.int 77))),
   (.infixOp .imp (.infixOp .eq (.var 4) (.bool false)) (.infixOp .and (.infixOp .le (.int 0) (.var 6)) (.infixOp .le (.var 6) (.int 255)))),
   (.infixOp .imp (.infixOp .eq (.var 4) (.bool true)) (.infixOp .eq (.var 7) (.var 5))),
   (.infixOp .imp (.infixOp .eq (.var 4) (.bool false)) (.infixOp .eq (.var 7) (.var 6)))]⟩,
  "main::boundary#s4.postcondition.2",Steps.unpack 32 0x8674b8335a20852fbf3beebfee8d7a08436a655b52e918bfaf329492e2e35ee8,
  [[0,1,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,1,0,0,1,0,0,0,1],[0,1,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,1,0,1,0,0,0,1,0]],[matrix1_0,matrix1_1,matrix1_2,matrix1_3]⟩

def items : List Item := [item0,item1]

theorem counts : items.map (fun x => x.matrices.length) = [2,4] := rfl

end Makoto.S1.Raw.Full.Goal.Cert.Octet
