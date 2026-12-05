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
   (.branch (.copy 5) [(.letv 7 (.use (.const (.flag true))))] [(.letv 8 (.binary .eq (.copy 2) (.const (.word 0)))),
   (.letv 7 (.use (.copy 8)))]),
   (.branch (.copy 7) [(.letv 9 (.use (.const (.flag true))))] [(.letv 10 (.binary .div (.const (.word 65536)) (.copy 3))),
   (.letv 11 (.binary .gt (.copy 2) (.copy 10))),
   (.letv 9 (.use (.copy 11)))]),
   (.branch (.copy 9) [(.ret (.const (.flag false)))] []),
   (.letv 12 (.len ⟨0, none⟩)),
   (.letv 13 (.binary .mul (.const (.word 3)) (.copy 3))),
   (.letv 14 (.binary .mul (.copy 13) (.copy 2))),
   (.letv 15 (.binary .ne (.copy 12) (.copy 14))),
   (.branch (.copy 15) [(.ret (.const (.flag false)))] []),
   (.letv 16 (.use (.const (.word 0))))]

def columnHead : List Stmt :=
  [(.letv 17 (.binary .lt (.copy 16) (.copy 2)))]

def beginColumn : List Stmt :=
  [(.letv 18 (.repeat (.const (.word 0)) 7)),
   (.letv 19 (.repeat (.const (.word 0)) 7)),
   (.letv 20 (.use (.const (.word 0)))),
   (.letv 21 (.use (.const (.word 0)))),
   (.letv 22 (.use (.const (.flag false)))),
   (.letv 23 (.use (.const (.word 0))))]

def rowHead : List Stmt :=
  [(.letv 24 (.binary .lt (.copy 23) (.copy 3)))]

def loadWeight : List Stmt :=
  [(.bounds 25 (.copy 23) ⟨1, none⟩),
   (.letv 26 (.load ⟨1, some 25⟩)),
   (.letv 27 (.binary .ne (.copy 26) (.const (.word 0))))]

def readFields : List Stmt :=
  [(.letv 28 (.binary .mul (.copy 23) (.copy 2))),
   (.letv 29 (.binary .add (.copy 28) (.copy 16))),
   (.letv 30 (.binary .mul (.const (.word 3)) (.copy 29))),
   (.bounds 31 (.copy 30) ⟨0, none⟩),
   (.letv 32 (.load ⟨0, some 31⟩)),
   (.letv 33 (.binary .add (.copy 30) (.const (.word 1)))),
   (.bounds 34 (.copy 33) ⟨0, none⟩),
   (.letv 35 (.load ⟨0, some 34⟩)),
   (.letv 36 (.binary .add (.copy 30) (.const (.word 2)))),
   (.bounds 37 (.copy 36) ⟨0, none⟩),
   (.letv 38 (.load ⟨0, some 37⟩)),
   (.letv 39 (.binary .gt (.copy 32) (.const (.word 1))))]

def checkSign : List Stmt :=
  [(.branch (.copy 39) [(.ret (.const (.flag false)))] [])]

def testHigh : List Stmt :=
  [(.letv 40 (.binary .eq (.copy 38) (.const (.word 0))))]

def testLow : List Stmt :=
  [(.branch (.copy 40) [(.letv 42 (.binary .le (.copy 35) (.const (.word 4294967295)))),
   (.letv 41 (.use (.copy 42)))] [(.letv 41 (.use (.const (.flag false))))])]

def testWeight : List Stmt :=
  [(.branch (.copy 41) [(.letv 44 (.binary .le (.copy 26) (.const (.word 65535)))),
   (.letv 43 (.use (.copy 44)))] [(.letv 43 (.use (.const (.flag false))))])]

def classify := testHigh ++ testLow ++ testWeight

def shortNegative : List Stmt :=
  [(.letv 46 (.load ⟨21, none⟩)),
   (.letv 47 (.binary .mul (.copy 35) (.copy 26))),
   (.letv 48 (.binary .add (.copy 46) (.copy 47))),
   (.assign ⟨21, none⟩ (.copy 48))]

def shortPositive : List Stmt :=
  [(.letv 49 (.load ⟨20, none⟩)),
   (.letv 50 (.binary .mul (.copy 35) (.copy 26))),
   (.letv 51 (.binary .add (.copy 49) (.copy 50))),
   (.assign ⟨20, none⟩ (.copy 51))]

def shortRow : List Stmt :=
  [.letv 45 (.binary .eq (.copy 32) (.const (.word 1))), .branch (.copy 45) shortNegative shortPositive]

def wideNegative (pid : Nat) : List Stmt :=
  [(.call 56 pid [(.mutable 19),
   (.value (.copy 35)),
   (.value (.copy 38)),
   (.value (.copy 26))]),
   (.letv 57 (.use (.copy 56))),
   (.letv 58 (.neg (.copy 57))),
   (.branch (.copy 58) [(.ret (.const (.flag false)))] [])]

def widePositive (pid : Nat) : List Stmt :=
  [(.call 59 pid [(.mutable 18),
   (.value (.copy 35)),
   (.value (.copy 38)),
   (.value (.copy 26))]),
   (.letv 60 (.use (.copy 59))),
   (.letv 61 (.neg (.copy 60))),
   (.branch (.copy 61) [(.ret (.const (.flag false)))] [])]

def wideNonzero (pid : Nat) : List Stmt :=
  [.assign ⟨22,none⟩ (.const (.flag true)), .letv 55 (.binary .eq (.copy 32) (.const (.word 1))),
   .branch (.copy 55) (wideNegative pid) (widePositive pid)]
def widePresence : List Stmt :=
  [(.letv 52 (.binary .ne (.copy 35) (.const (.word 0)))),
   (.branch (.copy 52) [(.letv 53 (.use (.const (.flag true))))] [(.letv 54 (.binary .ne (.copy 38) (.const (.word 0)))),
   (.letv 53 (.use (.copy 54)))])]

def wideRow (pid : Nat) := widePresence ++ [.branch (.copy 53) (wideNonzero pid) []]
def addRow (pid : Nat) := [Stmt.branch (.copy 43) shortRow (wideRow pid)]

def nonzeroInput (pid : Nat) := readFields ++ checkSign ++ classify ++ addRow pid
def nextRow : List Stmt :=
  [(.letv 62 (.load ⟨23, none⟩)),
   (.letv 63 (.binary .add (.copy 62) (.const (.word 1)))),
   (.assign ⟨23, none⟩ (.copy 63))]

def weightChoice (pid : Nat) := Stmt.branch (.copy 27) (nonzeroInput pid) []
def rowBody (pid : Nat) := loadWeight ++ [weightChoice pid] ++ nextRow
def rowLoop (pid : Nat) := Stmt.loop rowHead (.copy 24) (rowBody pid)

def shortCheck : List Stmt :=
  [(.letv 65 (.binary .eq (.copy 16) (.const (.word 0)))),
   (.branch (.copy 65) [(.letv 67 (.binary .le (.copy 21) (.copy 20))),
   (.letv 66 (.use (.copy 67)))] [(.letv 66 (.use (.const (.flag false))))]),
   (.branch (.copy 66) [(.letv 68 (.use (.const (.flag true))))] [(.letv 69 (.binary .ne (.copy 16) (.const (.word 0)))),
   (.branch (.copy 69) [(.letv 71 (.binary .ne (.copy 21) (.copy 20))),
   (.letv 70 (.use (.copy 71)))] [(.letv 70 (.use (.const (.flag false))))]),
   (.letv 68 (.use (.copy 70)))]),
   (.branch (.copy 68) [(.ret (.const (.flag false)))] [])]

def orderCall (gid : Nat) : Stmt := .call 80 gid [.shared 19,.shared 18]
def compareConst (gid : Nat) : List Stmt :=
  [orderCall gid, .letv 81 (.neg (.copy 80)), .branch (.copy 81) [.ret (.const (.flag false))] []]
def compareVar : List Stmt :=
  [.letv 82 (.binary .ne (.copy 19) (.copy 18)), .branch (.copy 82) [.ret (.const (.flag false))] []]
def compareWide (gid : Nat) : List Stmt :=
  [.letv 79 (.binary .eq (.copy 16) (.const (.word 0))), .branch (.copy 79) (compareConst gid) compareVar]
def bothAdded (gid : Nat) : List Stmt :=
  [.letv 75 (.use (.copy 74)), .letv 76 (.neg (.copy 73)),
   .branch (.copy 76) [.letv 77 (.use (.const (.flag true)))]
      [.letv 78 (.neg (.copy 75)), .letv 77 (.use (.copy 78))],
   .branch (.copy 77) [.ret (.const (.flag false))] []] ++ compareWide gid
def negativeCall (aid : Nat) := Stmt.call 74 aid [.mutable 19,.value (.const (.word 0)),.value (.copy 21)]
def positiveCall (aid : Nat) := Stmt.call 72 aid [.mutable 18,.value (.const (.word 0)),.value (.copy 20)]
def wideCheck (aid gid : Nat) : List Stmt :=
  [positiveCall aid,.letv 73 (.use (.copy 72)),negativeCall aid] ++ bothAdded gid

def selectSize : List Stmt :=
  [(.letv 64 (.neg (.copy 22)))]

def nextCol : List Stmt :=
  [(.letv 83 (.load ⟨16, none⟩)),
   (.letv 84 (.binary .add (.copy 83) (.const (.word 1)))),
   (.assign ⟨16, none⟩ (.copy 84))]

def checkColumn (aid gid : Nat) := selectSize ++ [.branch (.copy 64) shortCheck (wideCheck aid gid)]
def columnBody (aid pid gid : Nat) := beginColumn ++ [rowLoop pid] ++ checkColumn aid gid ++ nextCol
def columnLoop (aid pid gid : Nat) := Stmt.loop columnHead (.copy 17) (columnBody aid pid gid)
def compiled (aid pid gid : Nat) : Fn :=
  ⟨85, entry ++ [columnLoop aid pid gid, .ret (.const (.flag true))]⟩

def result (p : Nat → Option Fn) (fuel : Nat) (fr : Frame) (stmts : List Stmt) :=
  (run p fuel fr stmts).map Prod.fst

def frame (col : Nat) (pos neg : List Nat) (a b : Nat) (wide : Bool) (s : Scratch) : Frame :=
  #[s 0, s 1, s 2, s 3, s 4, s 5, s 6, s 7, s 8, s 9,
    s 10, s 11, s 12, s 13, s 14, s 15, .word col, s 17, .words pos, .words neg,
    .word a, .word b, .flag wide, s 23, s 24, s 25, s 26, s 27, s 28, s 29,
    s 30, s 31, s 32, s 33, s 34, s 35, s 36, s 37, s 38, s 39,
    s 40, s 41, s 42, s 43, s 44, s 45, s 46, s 47, s 48, s 49,
    s 50, s 51, s 52, s 53, s 54, s 55, s 56, s 57, s 58, s 59,
    s 60, s 61, s 62, s 63, s 64, s 65, s 66, s 67, s 68, s 69,
    s 70, s 71, s 72, s 73, s 74, s 75, s 76, s 77, s 78, s 79,
    s 80, s 81, s 82, s 83, s 84]

end NativeProof.Matrix
