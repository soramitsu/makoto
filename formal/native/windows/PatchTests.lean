import PairFailures

open Windows

-- Two words saved by the writer, plus one stale byte on x86-64.
private def words := 11 + 22 * 2^64 + 33 * 2^128
private def frame : State := {pc := .api .writeFile, regs := 0, stack := {}}
private def x86 := patch 3912 words frame
private def arm := patch 4032 words frame

example : readBits x86.stack.bytes (8*3912) 64 = 11 := by decide +kernel
example : readBits x86.stack.bytes (8*3920) 64 = 22 := by decide +kernel
example : readBits x86.stack.bytes (8*3880) 8 = 33 := by decide +kernel
example : readBits arm.stack.bytes (8*3880) 8 = 0 := by decide +kernel
example : readBits arm.stack.bytes (8*4040) 64 = 22 := by decide +kernel
example : patch 3912 0 x86 = frame := by decide +kernel
example : patch 3912 0 {x86 with regs := 1} ≠ frame := by decide +kernel
example : patch 3912 0 {x86 with stack := {x86.stack with tags := 1}} ≠ frame := by decide +kernel

-- Disallow even a one-byte overlap during a retry. A pointer into the
-- file is unaffected by any changes in stack storage.
example : below 3912 (.stack 3872) 8 = true := by decide +kernel
example : below 3912 (.stack 3873) 8 = false := by decide +kernel
example : below 3912 (.stack 3880) 1 = false := by decide +kernel
example : below 3912 (.stack 3884) 4 = true := by decide +kernel
example : below 3912 (.stack 3905) 8 = false := by decide +kernel
example : below 4032 (.stack 4032) 1 = false := by decide +kernel
example : below 4032 (.image 4032) 1 = true := by decide +kernel

private def fixture : Image where
  arm := true
  entry := 0
  base := 0
  code _ := none
  sections := []
  pointers := []

private def args :=
  setReg (setReg (setReg 0 31 (.stack 4000)) 1 (.image 4200)) 3 (.stack 4028)
private def ready := {frame with regs := args}
example : retry fixture 4032 ready 1 = true := by decide +kernel
example : retry fixture 4031 ready 1 = false := by decide +kernel
example : retry fixture 4032 ready 0 = false := by decide +kernel
example : retry fixture 4032 {ready with regs := setReg args 1 (.stack 4000)} 1 = false := by
  decide +kernel
example : safeExpr fixture ready 4032 (.load 8 (.lit (.stack 4028))) = false := by decide +kernel
example : safeEffect fixture ready 4032 (.store 4 (.lit (.stack 4032)) (.reg 0)) = false := by
  decide +kernel
