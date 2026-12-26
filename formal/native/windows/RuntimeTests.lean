/- Regression controls for instruction effects and the Windows import ABI. -/
import Arm64

namespace Windows.RuntimeTests

private def program (arm : Bool) (scenario : Scenario := {}) : Image :=
  ⟨arm, 0, 0, fun _ => none, [], [], scenario⟩

private def reg (s : State) (r : Nat) (v : Val) : State :=
  { s with regs := setReg s.regs r v }

-- The escape reader toggles bit 5 in W0. Writing W0 clears the high
-- half of X0 and leaves the prior comparison's Z and C flags alone.
#guard (List.range 256).all fun b => (do
  let p := program true
  let s := reg (reg (reg (initial p) 0 (.num (2^63 + b))) 64 (.num 1)) 65 (.num 0)
  let t ← execute p s (← Arm64.decode 0 0x521b0000)
  guard (t.pc == .image 4 && getReg t.regs 0 == .num (b ^^^ 32))
  guard (getReg t.regs 64 == .num 1 && getReg t.regs 65 == .num 0) : Option Unit).isSome

-- EOR X1, X2, #0xaaaaaaaaaaaaaaaa repeats a rotated two-bit mask.
-- EOR X2, XZR, #0x8000000000000001 rotates a single 64-bit element.
#guard (do
  let p := program true
  let s := reg (initial p) 2 (.num 0x5555555555555555)
  let t ← execute p s (← Arm64.decode 0 0xd201f041)
  guard (getReg t.regs 1 == .num 0xffffffffffffffff)
  let u ← execute p t (← Arm64.decode 4 0xd24107e2)
  guard (getReg u.regs 2 == .num 0x8000000000000001) : Option Unit).isSome

-- Reject X18, an unmodeled SP destination, N=1 on a W register,
-- an all-ones bitmask encoding and ANDS with a non-ZR destination.
#guard [0x521b0012, 0x521b0240, 0x521b001f, 0x525b0000, 0xd240fc00, 0x721b0000].all
  fun w => (Arm64.decode 0 w).isNone

-- An unknown operand may propagate, but cannot decide a branch or a guard.
#guard
  let p := program true
  let s := initial p
  let x := Expr.bin .eq (.reg 1) (.lit (.num 0))
  eval p s x == some .unknown &&
  (execute p s ⟨4, [.jump (.choose x (.lit (.image 8)) (.lit (.image 4)))]⟩).isNone &&
  (execute p s ⟨4, [.require x]⟩).isNone &&
  (external p s .exitProcess).isNone

-- A push spills the old SP. Releasing then reusing its frame clears the tag.
#guard (do
  let p := program true
  let push := Effect.set 31 (.lit (.stack 4080))
  let spill := Effect.store 8 (.lit (.stack 4080)) (.reg 31)
  guard (execute p (initial p) ⟨4, [spill]⟩).isNone
  let s ← execute p (initial p) ⟨4, [push, spill]⟩
  guard (load p s (.stack 4080) 8 == some (.stack 4096))
  guard (load p s (.stack 4080) 4 == some .unknown)
  guard (load p s (.stack 4079) 1).isNone
  guard (load p s (.stack 4089) 8).isNone
  let popped ← execute p s ⟨8, [.set 31 (.load 8 (.reg 31))]⟩
  let reused ← execute p popped ⟨12, [push]⟩
  guard (load p reused (.stack 4080) 8 == some .unknown) : Option Unit).isSome

-- x64 return address, home area, fifth argument, byte count and data.
private def writeCall : State :=
  let s := reg (initial (program false)) 4 (.stack 3976)
  let s := reg (reg s 1 .stdout) 2 (.stack 4032)
  let s := reg (reg s 8 (.num (2^32 + 2))) 9 (.stack 4024)
  let mem := (s.stack.put 3976 8 (.image 32)).put 3984 8 (.stack 4032)
  { (reg s 3 .heap) with stack := (mem.put 4016 8 (.num 0)).put 4032 2 (.num 0x4241) }

#guard (do
  let p := program false { writeLimit := 1 }
  let s := writeCall
  let .inr t ← external p s .writeFile | none
  guard (t.pc == .image 32 && t.sp p == some 3984 && t.out == [65])
  guard (getReg t.regs 0 == .nonzero32 && getReg t.regs 3 == .heap && getReg t.regs 2 == .unknown)
  guard (load p t (.stack 4024) 4 == some (.num 1))
  guard ([3976, 3984, 4016].all fun a => t.stack.load a 8 == .unknown)
  let .inr failed ← external (program false { failAfter := some 0 }) s .writeFile | none
  guard (failed.out.isEmpty && getReg failed.regs 0 == .knownLow 32 0)
  guard (load p failed (.stack 4024) 4 == some (.num 0)) : Option Unit).isSome

-- Reject aliasing, a non-null OVERLAPPED and an undefined byte beyond the
-- short write. The whole requested buffer must be readable.
#guard
  let s := writeCall
  let bad := fun t => (external (program false { writeLimit := 1 }) t .writeFile).isNone
  bad (reg s 9 (.stack 3984)) && bad (reg s 9 (.stack 4032)) &&
  bad (reg s 1 .stdin) && bad (reg s 4 (.stack 3984)) &&
  bad { s with stack := s.stack.put 4016 8 (.num 1) } &&
  bad { s with stack := s.stack.clear 4033 4034 }

-- ARM64 passes arguments in X0 onward and the return PC in X30.
private def armCall (s : State) (args : List Val) : State :=
  args.zipIdx.foldl (fun t (v, i) => reg t i v) (reg s 30 (.image 32))

private def readCall : State :=
  let s := reg (initial (program true)) 31 (.stack 4080)
  armCall { s with stack := s.stack.put 4080 1 (.num 42) }
    [.stdin, .stack 4080, .num 1, .stack 4084, .num 0]

#guard (do
  let p := program true { input := [.byte 255] }
  let s := readCall
  let .inr t ← external p s .readFile | none
  guard (t.pc == .image 32 && getReg t.regs 0 == .nonzero32)
  guard (load p t (.stack 4080) 1 == some (.num 255) && load p t (.stack 4084) 4 == some (.num 1))
  guard (external p { s with consumed := t.consumed } .readFile).isNone
  guard (external p (reg s 4 (.num 1)) .readFile).isNone
  guard (external p (reg s 2 (.num 2)) .readFile).isNone
  let .inr eof ← external (program true { input := [.eof] }) s .readFile | none
  guard (getReg eof.regs 0 == .nonzero32 && load p eof (.stack 4084) 4 == some (.num 0))
  guard (load p eof (.stack 4080) 1 == some .unknown)
  let .inr err ← external (program true { input := [.error 109] }) s .readFile | none
  guard (getReg err.regs 0 == .knownLow 32 0 && load p err (.stack 4080) 1 == some .unknown)
  let .inr code ← external p (armCall err []) .getLastError | none
  guard (getReg code.regs 0 == .knownLow 32 109) : Option Unit).isSome

#guard (do
  let p := program true
  let s := armCall (initial p) [.heap, .num 8, .num 16]
  guard (external p (reg s 1 (.num 0)) .heapAlloc).isNone
  guard (external p (reg s 2 (.num (2^32 + 16))) .heapAlloc).isNone
  let .inr fail ← external (program true { allocationFails := true }) s .heapAlloc | none
  guard (getReg fail.regs 0 == .num 0 && fail.allocations.isEmpty)
  let .inr t ← external p s .heapAlloc | none
  guard (getReg t.regs 0 == .block 0 0 && load p t (.block 0 8) 8 == some (.num 0))
  guard (store p t (.block 0 9) 8 (.num 1)).isNone
  guard (external p { s with allocationAttempts := word } .heapAlloc).isNone
  let .inl leaked ← external p (armCall t [.num 0]) .exitProcess | none
  guard (leaked.live == [16])
  let free := fun u ptr => external p (armCall u [.heap, .num 0, ptr]) .heapFree
  guard (free t (.block 0 1)).isNone
  let .inr freed ← free t (.block 0 0) | none
  guard ((load p freed (.block 0 0) 1).isNone && (free freed (.block 0 0)).isNone) : Option Unit).isSome

-- IDs and offsets fill separate words. Partial stores neither transfer an ID
-- nor change a neighboring pointer whose bytes were untouched.
#guard
  let ptr := Val.block (word-1) (word-1)
  let mem := (Storage.put {} 0 8 ptr).put 8 8 (.block 7 0)
  ptr.pack < 2^136 && getReg (setReg 0 2 ptr) 2 == ptr && mem.load 0 8 == ptr &&
  getReg (setReg 0 2 (.block 1 word)) 2 == .unknown &&
  (mem.put 0 8 (.block word 0)).load 0 8 == .unknown &&
  (List.range 8).all fun i =>
    let damaged := mem.put i 1 (.block 3 0)
    damaged.load 0 8 == .unknown && damaged.load 8 8 == .block 7 0

-- Two live blocks survive a failed third request. Reallocating after free
-- cannot revive a stale pointer, including one restored from memory.
#guard (do
  let p := program true { failAllocationAt := some 2 }
  let alloc := fun s n => external p (armCall s [.heap, .num 8, .num n]) .heapAlloc
  let free := fun s ptr => external p (armCall s [.heap, .num 0, ptr]) .heapFree
  let finish := fun s => external p (armCall s [.num 0]) .exitProcess
  let .inr a ← alloc (reg (initial p) 31 (.stack 4080)) 16 | none
  let .inr b ← alloc a 8 | none
  let ptr := getReg b.regs 0
  guard (ptr == .block 1 0 && (load p b (.block 1 8) 1).isNone)
  let b ← store p b (.block 0 0) 8 (.num 42)
  let b ← store p b (.block 0 8) 8 ptr
  let b ← store p b (.stack 4080) 8 (Val.binary .add ptr (.num 4))
  let .inr failed ← alloc b 16 | none
  let .inl failedExit ← finish failed | none
  guard (getReg failed.regs 0 == .num 0 && failedExit.live == [16, 8])
  let saved ← load p failed (.stack 4080) 8
  guard (saved == .block 1 4 && Val.binary .sub saved (.num 4) == ptr)
  let written ← store p failed saved 4 (.num 9)
  guard (load p written (.block 1 4) 4 == some (.num 9))
  guard (load p written (.block 0 0) 8 == some (.num 42))
  let .inr freed ← free written ptr | none
  let .inr fresh ← alloc freed 8 | none
  let stale ← load p fresh (.block 0 8) 8
  guard (getReg fresh.regs 0 == .block 3 0 && load p fresh (.block 3 0) 8 == some (.num 0))
  guard (stale == ptr && (load p fresh stale 1).isNone && (store p fresh stale 1 (.num 1)).isNone)
  guard (free fresh stale).isNone
  let .inr last ← free fresh (.block 0 0) | none
  let .inl left ← finish last | none
  guard (left.live == [8])
  let .inr done ← free last (.block 3 0) | none
  let .inl o ← finish done | none
  guard (o.status == 0 && o.live.isEmpty) : Option Unit).isSome

-- A second read consumes its own event. A missing event cannot stand in for EOF.
#guard (do
  let p := program true {input := [.byte 21, .byte 37, .eof]}
  let read := fun n => external p {readCall with consumed := n} .readFile
  let .inr first ← read 0 | none
  let .inr second ← read first.consumed | none
  let .inr eof ← read second.consumed | none
  guard (load p first (.stack 4080) 1 == some (.num 21))
  guard (load p second (.stack 4080) 1 == some (.num 37))
  guard (load p eof (.stack 4084) 4 == some (.num 0))
  guard (read eof.consumed).isNone : Option Unit).isSome

-- A failed call need not imply a permanently failed output device.
#guard (do
  let p := program false {writes := [.limit 1, .failure, .limit 0]}
  let write := fun n => external p {writeCall with writeCalls := n} .writeFile
  let .inr short ← write 0 | none
  let .inr failed ← write short.writeCalls | none
  let .inr stalled ← write failed.writeCalls | none
  let .inr recovered ← write stalled.writeCalls | none
  guard (short.out == [65] && failed.out.isEmpty && stalled.out.isEmpty)
  guard (getReg failed.regs 0 == .knownLow 32 0 && getReg stalled.regs 0 == .nonzero32)
  guard (recovered.out == [65, 66] && recovered.writeCalls == 4) : Option Unit).isSome

end Windows.RuntimeTests
