import RetailBackend

/-! Native Lean replay of the step monitor. The only starting state is the
checked boot packet. This executable never installs a recorded intermediate
state. All subsequent register values, addresses and bytes come from execute.
Use step_replay.py to check input identities, evidence bounds and endpoints. -/
namespace NiuePay.RetailRunner
open RetailDecode RetailDelta RetailBytes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

@[inline] def octet (b : ByteArray) (i : Nat) := (b[i]?.getD 0).toNat

def little (b : ByteArray) (i n : Nat) : Nat := Id.run do
  let mut v := 0
  for j in [0:n] do
    v := v ||| (octet b (i+j) <<< (8*j))
  return v

structure State extends RetailBackend.State where
  pos : Nat := 0
  reads : Nat := 0
  stores : Nat := 0
  walks : Nat := 0
  changes : Nat := 0
  deriving Inhabited

def parseBoot (b : ByteArray) : Option State := do
  guard (b.size = 50542768 ∧ little b 0 8 = 0x100177628 ∧ little b 24 8 = 13)
  guard (little b 8 8 = 0x340000000 ∧ little b 16 8 = 20069979 ∧ little b 32 8 = 0)
  let flags := little b (40+8*32) 8
  guard (flags = ((flags >>> 28) &&& 15) <<< 28)
  let mut r := #[]
  for j in [0:65] do
    let start := if j < 33 then 40+8*j else 40+8*33+16*(j-33)
    let v := little b start (if j < 33 then 8 else 16)
    r := r.push (if j == 32 then v >>> 28 else v)
  let mut regions := #[]
  let mut pos := 1024
  for j in [0:13] do
    let base := little b (816+16*j) 8
    let len := little b (824+16*j) 8
    guard (0 < len ∧ pos+len ≤ b.size)
    regions := regions.push (Region.mk base (b.extract pos (pos+len)))
    pos := pos+len
  guard (pos = b.size)
  return {pc := little b 0 8, regs := r, regions}

def initialized (s : State) : Bool :=
  s.pc == 0x100177628 && s.pos == 0 && s.regs.size == 65 &&
  (List.range 65).all (fun i => RetailBackend.bounded (i,RetailBackend.values s.regs i)) &&
  s.regions.size == 13 && s.regions.toList.all fun obj =>
    decide (2^32 ≤ obj.lo ∧ obj.lo + obj.bytes.size ≤ 2^34)

def boot (b : ByteArray) : Option State :=
  (parseBoot b).filter initialized

/-- Compare every predicted change in canonical order, including both halves
of Q registers. See RetailDelta.exactChanges for the coverage theorem. -/
def registers (r : Registers) (e : Effect) (b : ByteArray) (start count : Nat) : Bool := Id.run do
  let expected := changes r e
  if count != expected.length then return false
  let mut p := start
  for k in expected do
    if k ≥ 97 || octet b p != k || little b (p+1) 8 != unpacked (updated e.writes r) k then
      return false
    p := p+9
  return true

def dataMatches (b : ByteArray) (p events : Nat) (data : Option Transfer)
    (count direction : Nat) : Bool := Id.run do
  -- Index 4 of the single table, then the four fetched bytes.
  if little b p 8 != 0x2021222324252627 || little b (p+8) 4 != 0x00010203 then
    return false
  match data with
  | none => return events == 12 && count == 0 && direction == 0
  | some t =>
    if count != t.bytes || direction != t.store.toNat || t.unitBytes == 0 ||
        count % t.unitBytes != 0 || events != 12 + count + 8*(count/t.unitBytes) then return false
    let mut pos := p+12
    for i in [0:count] do
      if i % t.unitBytes == 0 then
        let root := ((t.address+i) >>> 30)*8
        for j in [0:8] do
          if octet b (pos+j) != root+7-j then return false
        pos := pos+8
      if octet b pos != 128+i then return false
      pos := pos+1
      let req := request t i
      let a := p+events+9*i
      if little b a 8 != req.address || octet b (a+8) != req.value.toNat then
        return false
    return pos == p+events

def step (b : ByteArray) (s : State) (idx : Nat) : Except String State := do
  let p := s.pos
  if p+16 > b.size then throw "incomplete header"
  let events := octet b (p+12)
  let count := octet b (p+13)
  let direction := octet b (p+14)
  let changes := octet b (p+15)
  let regs := p+16+events+9*count
  let finish := regs+9*changes
  if finish > b.size || events < 12 || count > 32 || direction > 1 || changes > 97 then
    throw "bad record bounds"
  let code := s.regions[4]!
  if s.pc < code.lo || s.pc+4 > code.lo+code.bytes.size || s.pc%4 != 0 then
    throw "fetch outside image"
  let some (word,e,next) := RetailBackend.advance s.toState idx | throw "invalid machine step"
  if word != little b (p+8) 4 then throw "fetched word"
  let r := RetailBackend.values s.regs
  if e.next != little b p 8 then throw s!"next PC expected {e.next} got {little b p 8}"
  if !dataMatches b (p+16) events e.data count direction then throw s!"byte events {repr e.data}"
  if !registers r e b regs changes then
    throw s!"register delta {repr e.writes}, recorded {repr ((List.range changes).map fun i =>
      (octet b (regs+9*i), little b (regs+9*i+1) 8))}"
  let mut seen : Nat := 0
  for (j,_) in e.writes do
    if seen.testBit j then
      throw "invalid register effect"
    seen := seen ||| (1 <<< j)
  return {
    toState := next
    pos := finish
    reads := s.reads + (if direction == 0 then count else 0)
    stores := s.stores + direction*count
    walks := s.walks + events - count - 4
    changes := s.changes + changes
  }

/-- Each segment supplies a PC schedule followed by the closing register
bank and both mutable buffers. Check all of them without resetting any
state. Immutable regions can never be destinations of store. -/
def snapshot (s : State) (b : ByteArray) (p : Nat) : Bool :=
  little b p 8 == s.pc &&
  (List.range 97).all (fun i =>
    little b (p+8+i*8) 8 == unpacked (RetailBackend.values s.regs) i) &&
  s.regions[0]?.map (fun obj => obj.bytes.data) == some (b.extract (p+784) (p+4880)).data &&
  s.regions[1]?.map (fun obj => obj.bytes.data) == some (b.extract (p+4880) (p+4976)).data

/-- Tail recursion keeps the current state only. No checkpoint data ever
becomes a machine input. The proof in RetailWalk inverts the two loops. -/
def walk (raw history : ByteArray) : Nat → Nat → Nat → State → Except String State
  | 0, _, _, s => .ok s
  | n+1, j, p, s =>
    if s.pc != s.regions[4]!.lo + little history p 4 then
      .error s!"step {j} PC {s.pc} differs from schedule"
    else
      match step raw s j with
      | .error reason =>
        let word := little raw (s.pos+8) 4
        .error s!"step {j} PC {s.pc} word {word} file offset {s.pos}: {reason}"
      | .ok t => walk raw history n (j+1) (p+4) t

def blocks (raw history : ByteArray) : Nat → Nat → Nat → State → Except String State
  | 0, j, p, s =>
    if j != 20069979 || p != history.size then .error "incomplete schedule"
    else if s.pos != raw.size then .error "trailing instruction bytes"
    else .ok s
  | n+1, j, p, s =>
    let count := little history p 8
    let stop := p+8+4*count
    if count == 0 || j+count > 20069979 || stop+4976 > history.size then
      .error "invalid schedule length"
    else
      match walk raw history count j (p+8) s with
      | .error reason => .error reason
      | .ok t =>
        if snapshot t history stop then blocks raw history n (j+count) (stop+4976) t
        else .error s!"segment {32-n} snapshot mismatch"

def replay (img raw history : ByteArray) : Except String State :=
  match boot img with
  | none => .error "boot image"
  | some first => blocks raw history 33 0 0 first

def published (s : State) (j : Fin 96) : Option (BitVec 8) :=
  (readByte s.regions (BitVec.ofNat 64 (0x330000fa0+j.val)).toNat).map UInt8.toBitVec

end NiuePay.RetailRunner

open NiuePay.RetailRunner in
def main (args : List String) : IO Unit := do
  let [bootFile,streamFile,historyFile,output] := args | throw (IO.userError "expected boot, stream, schedule and output")
  let img ← IO.FS.readBinFile bootFile
  let raw ← IO.FS.readBinFile streamFile
  let history ← IO.FS.readBinFile historyFile
  let final ← IO.ofExcept (replay img raw history)
  if final.pc != 0x340000000 || final.reads != 50923864 || final.stores != 418392 ||
      final.walks != 217952040 then throw (IO.userError "incomplete execution")
  let mut result := ByteArray.empty
  for j in List.finRange 96 do
    let some x := published final j | throw (IO.userError "unmapped result")
    result := result.push x.toNat.toUInt8
  IO.FS.writeBinFile output result
  IO.println s!"{final.pc} {final.reads} {final.stores} {final.walks} {final.changes} {final.pos}"
