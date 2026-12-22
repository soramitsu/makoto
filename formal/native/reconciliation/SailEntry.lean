import SailPath
import RetailDelta
import RetailBytes

/-! Direct evaluation of each even retail piece using the independent decoder. The
instruction pages are read-only. The only readable data are the stack,
capture pointer and column headers. The stack is writable throughout.
The 96 output bytes become writable only for the final 34 steps.
The opening is supplied per piece. No later observation drives a step. -/
namespace NiuePay.SailEntry
open RetailDecode
open RetailTrace (emit word)
open RetailTraceData (pieces pages)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

/-- Append a fixed-width little-endian field, tracking the byte length
separately so final zero bytes cannot be silently dropped. -/
abbrev Buffer := Nat × Nat

def push (b : Buffer) (n v : Nat) : Buffer :=
  (b.1+n, b.2 + ((v % 2^(8*n)) <<< (8*b.1)))

def tags (t : Transfer) (b : Buffer) (i : Nat) : Buffer :=
  let top := ((t.address+i) >>> 30)*8
  let next := if i % t.unitBytes = 0 then
    (List.range 8).foldl (fun z j => push z 1 (top+7-j)) b else b
  push next 1 (128+i)

def packet (r : Registers) (w : Nat) (e : Effect) : Buffer :=
  let changes := (List.range 97).filter (fun k =>
    RetailDelta.unpacked r k != RetailDelta.unpacked (updated e.writes r) k)
  let start : Buffer := (12,0x000102032021222324252627)
  let order := match e.data with
    | none => start
    | some t => (List.range t.bytes).foldl (tags t) start
  let req := RetailBytes.requests e.data
  let head := push (push (0,0) 8 e.next) 4 w
  let fields := push (push (push (push head 1 order.1) 1 req.length) 1
    ((e.data.map Transfer.store).getD false).toNat) 1 changes.length
  let bytes := req.foldl (fun z a => push (push z 8 a.address) 1 a.value.toNat)
    (push fields order.1 order.2)
  changes.foldl (fun z k => push (push z 1 k) 8
    (RetailDelta.unpacked (updated e.writes r) k)) bytes

structure State where
  pc : Nat
  regs : Registers
  stack : Nat
  output : Nat
  index : Nat
  reads : Nat
  stores : Nat

def base := 0x30ffff000
def destination := 0x330000fa0

def octet (v i : Nat) := (v >>> (8*i)) % 256

def data (pointer header stack : Nat) : Memory := fun a =>
  if base ≤ a ∧ a < base+4096 then some (octet stack (a-base))
  else if 0x320000000 ≤ a ∧ a < 0x320000008 then some (octet pointer (a-0x320000000))
  else if 0x320002000 ≤ a ∧ a < 0x3200020c0 then some (octet header (a-0x320002000))
  else none

def write (stack offset len value : Nat) :=
  let hi := 8*(offset+len)
  (stack % 2^(8*offset)) ||| ((value % 2^(8*len)) <<< (8*offset)) ||| ((stack >>> hi) <<< hi)

theorem written (stack offset len value i : Nat) :
    (write stack offset len value).testBit i =
      if 8*offset ≤ i ∧ i < 8*(offset+len) then value.testBit (i-8*offset)
      else stack.testBit i := by
  simp only [write,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  by_cases lo : i < 8*offset
  · have hi : i < 8*(offset+len) := by omega
    simp [lo, Nat.not_le.mpr lo, Nat.not_le.mpr hi]
  have a : i ≥ 8*offset := by omega
  by_cases hi : i < 8*(offset+len)
  · have b : i-8*offset < 8*len := by omega
    simp [lo,hi,a,b,Nat.not_le.mpr hi]
  have b : ¬ i-8*offset < 8*len := by omega
  have c : i ≥ 8*(offset+len) := by omega
  simp [lo,hi,b,c,Nat.add_sub_of_le c]

def compute (pointer header : Nat) (s : State) : Option (State × Effect) := do
  guard (SailPath.located s.pc = true)
  let e ← execute s.regs (data pointer header s.stack) s.pc (word pages s.pc)
  let t := { s with pc := e.next, regs := updated e.writes s.regs, index := s.index+1 }
  match e.data with
  | none => return (t,e)
  | some a =>
    if a.store then
      let u := { t with stores := s.stores+a.bytes }
      if base ≤ a.address ∧ a.address+a.bytes ≤ base+4096 then
        return ({ u with stack := write s.stack (a.address-base) a.bytes a.value },e)
      else
        guard (20069945 ≤ s.index ∧ s.index < 20069979 ∧
          destination ≤ a.address ∧ a.address+a.bytes ≤ destination+96)
        return ({ u with output := write s.output (a.address-destination) a.bytes a.value },e)
    else return ({ t with reads := s.reads+a.bytes },e)

def step (pointer header : Nat) (s : State) (record : Nat × Buffer) : Option State := do
  guard (record.1 = s.pc)
  let (next,e) ← compute pointer header s
  guard (packet s.regs (word pages s.pc) e = record.2)
  return next

def piece (i : Nat) := ((pieces.drop i).take 1).flatMap emit

def run (path : List Nat) (pointer header : Nat) (s : State) (records : List Buffer) : Option State := do
  guard (path.length = records.length)
  (path.zip records).foldlM (step pointer header) s

def result (s : State) :=
  (s.pc, (List.range 97).map (RetailDelta.unpacked s.regs), s.stack, s.output, s.index, s.reads, s.stores)

/-- Run on the loaded instructions and data alone. -/
def advance (pointer header : Nat) : Nat → State → Option State
  | 0, s => some s
  | n+1, s => do
    let (next,_) ← compute pointer header s
    advance pointer header n next

theorem erase {pointer header : Nat} (records : List (Nat × Buffer)) {s t : State}
    (ok : records.foldlM (step pointer header) s = some t) :
    advance pointer header records.length s = some t := by
  induction records generalizing s with
  | nil => exact ok
  | cons r rs ih =>
    rw [List.foldlM_cons] at ok
    by_cases pc : r.1 = s.pc
    · cases he : compute pointer header s with
      | none => simp [step,guard,pc,he] at ok
      | some pair =>
        obtain ⟨u,e⟩ := pair
        by_cases body : packet s.regs (word pages s.pc) e = r.2
        · simp [step,guard,pc,he,body] at ok
          simp [advance,he,ih ok]
        · simp [step,guard,pc,he,body,failure] at ok
    · simp [step,guard,pc,failure] at ok

theorem independent {path : List Nat} {pointer header : Nat} {s : State} {records : List Buffer} {expected}
    (ok : (run path pointer header s records).map result = some expected) :
    (advance pointer header path.length s).map result = some expected := by
  obtain ⟨t,done,out⟩ := Option.map_eq_some_iff.mp ok
  by_cases size : path.length = records.length
  · simp [run,guard,size] at done
    have close := erase _ done
    rw [List.length_zip,size,Nat.min_self] at close
    rw [size,close]
    exact congrArg some out
  · simp [run,guard,size, failure] at done

#print axioms written
#print axioms erase
#print axioms independent
end NiuePay.SailEntry
