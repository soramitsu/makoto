import audit.NativeProof.ProductLoop

namespace NativeProof.Matrix
open CoreExec
open Comparison (Digits Scratch)
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

def entry : List Stmt :=
  [(.letv 3 (.len ⟨1, none⟩)),
   (.letv 4 (.binary .eq (.copy 3) (.const (.word 0)))),
   (.branch (.copy 4) [(.letv 5 (.use (.const (.flag true))))] [(.letv 6 (.binary .gt (.copy 3) (.const (.word 65536)))),
   (.letv 5 (.use (.copy 6)))]),
   (.branch (.copy 5) [(.ret (.const (.flag false)))] []),
   (.letv 7 (.binary .eq (.copy 2) (.const (.word 0)))),
   (.branch (.copy 7) [(.letv 8 (.use (.const (.flag true))))] [(.letv 9 (.binary .gt (.copy 2) (.const (.word 65536)))),
   (.letv 8 (.use (.copy 9)))]),
   (.branch (.copy 8) [(.ret (.const (.flag false)))] []),
   (.letv 10 (.binary .div (.const (.word 65536)) (.copy 3))),
   (.letv 11 (.binary .gt (.copy 2) (.copy 10))),
   (.branch (.copy 11) [(.ret (.const (.flag false)))] []),
   (.letv 12 (.binary .mul (.const (.word 3)) (.copy 3))),
   (.letv 13 (.binary .div (.const (.word 18446744073709551615)) (.copy 2))),
   (.letv 14 (.binary .gt (.copy 12) (.copy 13))),
   (.branch (.copy 14) [(.ret (.const (.flag false)))] []),
   (.letv 15 (.len ⟨0, none⟩)),
   (.letv 16 (.binary .mul (.copy 12) (.copy 2))),
   (.letv 17 (.binary .ne (.copy 15) (.copy 16))),
   (.branch (.copy 17) [(.ret (.const (.flag false)))] []),
   (.letv 18 (.use (.const (.word 0))))]

def columnHead : List Stmt :=
  [(.letv 19 (.binary .lt (.copy 18) (.copy 2)))]

def beginColumn : List Stmt :=
  [(.letv 20 (.repeat (.const (.word 0)) 7)),
   (.letv 21 (.repeat (.const (.word 0)) 7)),
   (.letv 22 (.use (.const (.word 0)))),
   (.letv 23 (.use (.const (.word 0)))),
   (.letv 24 (.use (.const (.flag false)))),
   (.letv 25 (.use (.const (.word 0))))]

def rowHead : List Stmt :=
  [(.letv 26 (.binary .lt (.copy 25) (.copy 3)))]

def loadWeight : List Stmt :=
  [(.bounds 27 (.copy 25) ⟨1, none⟩),
   (.letv 28 (.load ⟨1, some 27⟩)),
   (.letv 29 (.binary .ne (.copy 28) (.const (.word 0))))]

def readFields : List Stmt :=
  [(.letv 30 (.binary .mul (.copy 25) (.copy 2))),
   (.letv 31 (.binary .add (.copy 30) (.copy 18))),
   (.letv 32 (.binary .mul (.const (.word 3)) (.copy 31))),
   (.bounds 33 (.copy 32) ⟨0, none⟩),
   (.letv 34 (.load ⟨0, some 33⟩)),
   (.letv 35 (.binary .add (.copy 32) (.const (.word 1)))),
   (.bounds 36 (.copy 35) ⟨0, none⟩),
   (.letv 37 (.load ⟨0, some 36⟩)),
   (.letv 38 (.binary .add (.copy 32) (.const (.word 2)))),
   (.bounds 39 (.copy 38) ⟨0, none⟩),
   (.letv 40 (.load ⟨0, some 39⟩)),
   (.letv 41 (.binary .gt (.copy 34) (.const (.word 1))))]

def checkSign : List Stmt :=
  [(.branch (.copy 41) [(.ret (.const (.flag false)))] [])]

def testHigh : List Stmt :=
  [(.letv 42 (.binary .eq (.copy 40) (.const (.word 0))))]

def testLow : List Stmt :=
  [(.branch (.copy 42) [(.letv 44 (.binary .le (.copy 37) (.const (.word 4294967295)))),
   (.letv 43 (.use (.copy 44)))] [(.letv 43 (.use (.const (.flag false))))])]

def testWeight : List Stmt :=
  [(.branch (.copy 43) [(.letv 46 (.binary .le (.copy 28) (.const (.word 65535)))),
   (.letv 45 (.use (.copy 46)))] [(.letv 45 (.use (.const (.flag false))))])]

def classify := testHigh ++ testLow ++ testWeight

def shortNegative : List Stmt :=
  [(.letv 51 (.binary .sub (.const (.word 18446744073709551615)) (.copy 49))),
   (.letv 52 (.binary .gt (.copy 23) (.copy 51))),
   (.branch (.copy 52) [(.ret (.const (.flag false)))] []),
   (.letv 53 (.load ⟨23, none⟩)),
   (.letv 54 (.binary .add (.copy 53) (.copy 49))),
   (.assign ⟨23, none⟩ (.copy 54))]

def shortPositive : List Stmt :=
  [(.letv 55 (.binary .sub (.const (.word 18446744073709551615)) (.copy 49))),
   (.letv 56 (.binary .gt (.copy 22) (.copy 55))),
   (.branch (.copy 56) [(.ret (.const (.flag false)))] []),
   (.letv 57 (.load ⟨22, none⟩)),
   (.letv 58 (.binary .add (.copy 57) (.copy 49))),
   (.assign ⟨22, none⟩ (.copy 58))]

def shortRow : List Stmt :=
  [(.letv 47 (.binary .div (.const (.word 18446744073709551615)) (.copy 28))),
   (.letv 48 (.binary .gt (.copy 37) (.copy 47))),
   (.branch (.copy 48) [(.ret (.const (.flag false)))] []),
   (.letv 49 (.binary .mul (.copy 37) (.copy 28))),
   (.letv 50 (.binary .eq (.copy 34) (.const (.word 1)))),
   (.branch (.copy 50) shortNegative shortPositive)]

def wideNegative (pid : Nat) : List Stmt :=
  [(.call 63 pid [(.mutable 21),
   (.value (.copy 37)),
   (.value (.copy 40)),
   (.value (.copy 28))]),
   (.letv 64 (.use (.copy 63))),
   (.letv 65 (.neg (.copy 64))),
   (.branch (.copy 65) [(.ret (.const (.flag false)))] [])]

def widePositive (pid : Nat) : List Stmt :=
  [(.call 66 pid [(.mutable 20),
   (.value (.copy 37)),
   (.value (.copy 40)),
   (.value (.copy 28))]),
   (.letv 67 (.use (.copy 66))),
   (.letv 68 (.neg (.copy 67))),
   (.branch (.copy 68) [(.ret (.const (.flag false)))] [])]

def wideNonzero (pid : Nat) : List Stmt :=
  [.assign ⟨24,none⟩ (.const (.flag true)), .letv 62 (.binary .eq (.copy 34) (.const (.word 1))),
   .branch (.copy 62) (wideNegative pid) (widePositive pid)]
def widePresence : List Stmt :=
  [(.letv 59 (.binary .ne (.copy 37) (.const (.word 0)))),
   (.branch (.copy 59) [(.letv 60 (.use (.const (.flag true))))] [(.letv 61 (.binary .ne (.copy 40) (.const (.word 0)))),
   (.letv 60 (.use (.copy 61)))])]

def wideRow (pid : Nat) := widePresence ++ [.branch (.copy 60) (wideNonzero pid) []]
def addRow (pid : Nat) := [Stmt.branch (.copy 45) shortRow (wideRow pid)]

def nonzeroInput (pid : Nat) := readFields ++ checkSign ++ classify ++ addRow pid
def nextRow : List Stmt :=
  [(.letv 69 (.load ⟨25, none⟩)),
   (.letv 70 (.binary .add (.copy 69) (.const (.word 1)))),
   (.assign ⟨25, none⟩ (.copy 70))]

def weightChoice (pid : Nat) := Stmt.branch (.copy 29) (nonzeroInput pid) []
def rowBody (pid : Nat) := loadWeight ++ [weightChoice pid] ++ nextRow
def rowLoop (pid : Nat) := Stmt.loop rowHead (.copy 26) (rowBody pid)

def shortCheck : List Stmt :=
  [(.letv 72 (.binary .eq (.copy 18) (.const (.word 0)))),
   (.branch (.copy 72) [(.letv 74 (.binary .le (.copy 23) (.copy 22))),
   (.letv 73 (.use (.copy 74)))] [(.letv 73 (.use (.const (.flag false))))]),
   (.branch (.copy 73) [(.letv 75 (.use (.const (.flag true))))] [(.letv 76 (.binary .ne (.copy 18) (.const (.word 0)))),
   (.branch (.copy 76) [(.letv 78 (.binary .ne (.copy 23) (.copy 22))),
   (.letv 77 (.use (.copy 78)))] [(.letv 77 (.use (.const (.flag false))))]),
   (.letv 75 (.use (.copy 77)))]),
   (.branch (.copy 75) [(.ret (.const (.flag false)))] [])]

def orderCall (gid : Nat) : Stmt := .call 87 gid [.shared 21,.shared 20]
def compareConst (gid : Nat) : List Stmt :=
  [orderCall gid, .letv 88 (.neg (.copy 87)), .branch (.copy 88) [.ret (.const (.flag false))] []]
def compareVar : List Stmt :=
  [.letv 89 (.binary .ne (.copy 21) (.copy 20)), .branch (.copy 89) [.ret (.const (.flag false))] []]
def compareWide (gid : Nat) : List Stmt :=
  [.letv 86 (.binary .eq (.copy 18) (.const (.word 0))), .branch (.copy 86) (compareConst gid) compareVar]
def bothAdded (gid : Nat) : List Stmt :=
  [.letv 82 (.use (.copy 81)), .letv 83 (.neg (.copy 80)),
   .branch (.copy 83) [.letv 84 (.use (.const (.flag true)))]
      [.letv 85 (.neg (.copy 82)), .letv 84 (.use (.copy 85))],
   .branch (.copy 84) [.ret (.const (.flag false))] []] ++ compareWide gid
def negativeCall (aid : Nat) := Stmt.call 81 aid [.mutable 21,.value (.const (.word 0)),.value (.copy 23)]
def positiveCall (aid : Nat) := Stmt.call 79 aid [.mutable 20,.value (.const (.word 0)),.value (.copy 22)]
def wideCheck (aid gid : Nat) : List Stmt :=
  [positiveCall aid,.letv 80 (.use (.copy 79)),negativeCall aid] ++ bothAdded gid

def selectSize : List Stmt :=
  [(.letv 71 (.neg (.copy 24)))]

def nextCol : List Stmt :=
  [(.letv 90 (.load ⟨18, none⟩)),
   (.letv 91 (.binary .add (.copy 90) (.const (.word 1)))),
   (.assign ⟨18, none⟩ (.copy 91))]

def checkColumn (aid gid : Nat) := selectSize ++ [.branch (.copy 71) shortCheck (wideCheck aid gid)]
def columnBody (aid pid gid : Nat) := beginColumn ++ [rowLoop pid] ++ checkColumn aid gid ++ nextCol
def columnLoop (aid pid gid : Nat) := Stmt.loop columnHead (.copy 19) (columnBody aid pid gid)
def compiled (aid pid gid : Nat) : Fn :=
  ⟨92, entry ++ [columnLoop aid pid gid, .ret (.const (.flag true))]⟩

def result (p : Nat → Option Fn) (fuel : Nat) (fr : Frame) (stmts : List Stmt) :=
  (run p fuel fr stmts).map Prod.fst

def frame (col : Nat) (pos neg : List Nat) (a b : Nat) (wide : Bool) (s : Scratch) : Frame :=
  #[s 0, s 1, s 2, s 3, s 4, s 5, s 6, s 7, s 8, s 9,
    s 10, s 11, s 12, s 13, s 14, s 15, s 16, s 17, .word col, s 19,
    .words pos, .words neg, .word a, .word b, .flag wide, s 25, s 26, s 27, s 28, s 29,
    s 30, s 31, s 32, s 33, s 34, s 35, s 36, s 37, s 38, s 39,
    s 40, s 41, s 42, s 43, s 44, s 45, s 46, s 47, s 48, s 49,
    s 50, s 51, s 52, s 53, s 54, s 55, s 56, s 57, s 58, s 59,
    s 60, s 61, s 62, s 63, s 64, s 65, s 66, s 67, s 68, s 69,
    s 70, s 71, s 72, s 73, s 74, s 75, s 76, s 77, s 78, s 79,
    s 80, s 81, s 82, s 83, s 84, s 85, s 86, s 87, s 88, s 89,
    s 90, s 91]

end NativeProof.Matrix
