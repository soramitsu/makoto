namespace Norito.Release.StreamingRange
open Makoto.Crc64 Makoto.Crc64Fold
abbrev Byte := BitVec 8

-- Compute the exact native nibble update from the read-only 16-word table.
-- The native loop carries a finalized XZ checksum in X8, including at entry.
def nibble (w : Word) := (w >>> 4) ^^^ advance 4 (w &&& 15)
private theorem nibbleLinear (a b : Word) : nibble (a ^^^ b) = nibble a ^^^ nibble b := by
  have mask : (a ^^^ b) &&& 15 = (a &&& 15) ^^^ (b &&& 15) := by
    ext i hi
    simp only [BitVec.getElem_and,BitVec.getElem_xor]
    cases a[i] <;> cases b[i] <;> cases (15 : Word)[i] <;> rfl
  unfold nibble
  rw [BitVec.ushiftRight_xor_distrib,mask,advance_xor]
  ac_rfl

theorem nibbleCorrect (w : Word) : nibble w = advance 4 w :=
  linear_ext _ _ nibbleLinear (advance_xor 4) (by decide +kernel) w

structure Mem where
  byte : Nat → Byte
  word : Nat → Word

structure Cpu where
  x : Nat → Word
  reads : List (Nat × Nat)

def put (s : Cpu) (r : Nat) (v : Word) := { s with x := fun n => if n=r then v else s.x n }

def record (s : Cpu) (p n : Nat) := {s with reads := (p,n)::s.reads}

-- All data instructions between the compact loop's LDRB and SUBS. The
-- second instruction of EON complements its shifted second source operand.
inductive DataOp where
  | bytePost (rt rn imm : Nat)
  | xorShift (rd rn rm shift : Nat) (invert : Bool)
  | bic (rd rn rm : Nat)
  | table (rt rn rm : Nat)
  | mask (rd rn : Nat)
  deriving DecidableEq

def decodeData (w : Nat) : Option DataOp := do
  let d := w%32
  let n := w/32%32
  let m := w/65536%32
  if w &&& 0xffe00c00 == 0x38400400 then
    let imm := w/4096%512
    guard (imm < 256)
    return .bytePost d n imm
  if w &&& 0xffc00000 == 0xca400000 || w &&& 0xffc00000 == 0xca000000 then
    let amount := w/1024%64
    guard (w/4194304%4 == 1 || amount == 0)
    return .xorShift d n m amount (w/2097152%2==1)
  if w &&& 0xffe0fc00 == 0x8a200000 then return .bic d n m
  if w &&& 0xffe0fc00 == 0xf8607800 then return .table d n m
  if w &&& 0xfffffc00 == 0x92400c00 then return .mask d n
  none

def eval (m : Mem) (s : Cpu) : DataOp → Cpu
  | .bytePost d n imm =>
    let p := s.x n
    put (put (record s p.toNat 1) d ((m.byte p.toNat).setWidth 64)) n (p+BitVec.ofNat 64 imm)
  | .xorShift d n rm shift invert =>
    let v := s.x rm >>> shift
    put s d (s.x n ^^^ (if invert then ~~~v else v))
  | .bic d n rm => put s d (s.x n &&& ~~~s.x rm)
  | .table d n rm =>
    let p := s.x n+(s.x rm <<< 3)
    put (record s p.toNat 8) d (m.word p.toNat)
  | .mask d n => put s d (s.x n &&& 15)

def bitFinal (seed : Word) (b : Byte) := ~~~(byteUpdate (~~~seed) b)
def idx (s : Word) := (s &&& 15).toNat

theorem indexBound (w : Word) : idx w < 16 := by
  unfold idx
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

def operand (seed : Word) (b : Byte) := ~~~(seed ^^^ b.setWidth 64)

def dataOps : List DataOp := [.bytePost 13 10 1,.xorShift 14 8 13 0 false,.xorShift 8 8 13 0 true,
  .bic 13 11 14,.table 13 12 13,.xorShift 8 13 8 4 false,.mask 13 8,.table 13 12 13,.xorShift 8 13 8 4 true]

def pass (m : Mem) (s : Cpu) := dataOps.foldl (eval m) s

def TableMapped (m : Mem) (table : Nat) := ∀ i : Fin 16,
  m.word (table+8*i.val) = advance 4 (BitVec.ofNat 64 i.val)

def tableAddress (table : Word) (v : Word) := (table+((v &&& 15) <<< 3)).toNat

theorem tableAt (table v : Word) (fits : table.toNat+128 ≤ 2^64) : tableAddress table v = table.toNat + 8*idx v := by
  change (table+((v &&& 15) <<< 3)).toNat = _
  simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,idx]
  have bounded := indexBound v
  unfold idx at bounded
  change (table.toNat + (v &&& 15).toNat * 8 % 2^64) % 2^64 = table.toNat + 8*(v &&& 15).toNat
  omega

theorem tableWord {m table} (mapped : TableMapped m table.toNat) (fits : table.toNat+128 ≤ 2^64) (v : Word) :
    m.word (tableAddress table v) = advance 4 (v &&& 15) := by
  rw [tableAt table v fits]
  exact (show m.word (table.toNat+8*idx v) = advance 4 (v &&& 15) from by
    have eq := mapped ⟨idx v,indexBound v⟩
    simpa [idx] using eq)

private theorem xor_not (x y : Word) : x ^^^ (~~~y) = ~~~(x ^^^ y) := by
  ext i hi
  simp only [BitVec.getElem_xor,BitVec.getElem_not]
  cases x[i] <;> cases y[i] <;> rfl

private theorem operand_eq (seed : Word) (b : Byte) : operand seed b = (~~~seed) ^^^ b.setWidth 64 := by
  rw [operand,BitVec.xor_comm (~~~seed),xor_not,BitVec.xor_comm]

structure Trip (s t : Cpu) (m : Mem) where
  crc : t.x 8 = bitFinal (s.x 8) (m.byte (s.x 10).toNat)
  pointer : t.x 10 = s.x 10+1
  count : t.x 9 = s.x 9
  mask : t.x 11 = s.x 11
  table : t.x 12 = s.x 12
  reads : let v := operand (s.x 8) (m.byte (s.x 10).toNat)
          t.reads = [(tableAddress (s.x 12) (nibble v),8), (tableAddress (s.x 12) v,8), ((s.x 10).toNat,1)] ++ s.reads

theorem oneByte (m : Mem) (s : Cpu) (mask : s.x 11 = 15) (tbl : TableMapped m (s.x 12).toNat)
    (fits : (s.x 12).toNat+128 ≤ 2^64) : Trip s (pass m s) m := by
  let b := m.byte (s.x 10).toNat
  let v := operand (s.x 8) b
  have one := tableWord tbl fits v
  have two := tableWord tbl fits (nibble v)
  have left : (15 : Word) &&& ~~~(s.x 8 ^^^ b.setWidth 64) = v &&& 15 := BitVec.and_comm ..
  have start : s.x 8 ^^^ ~~~(b.setWidth 64) = v := xor_not ..
  have mid : m.word (tableAddress (s.x 12) v) ^^^ (v >>> 4) = nibble v := by rw [one,nibble,BitVec.xor_comm]
  have last : m.word (tableAddress (s.x 12) (nibble v)) ^^^ ~~~(nibble v >>> 4) = bitFinal (s.x 8) b := by
    rw [xor_not,two,BitVec.xor_comm]
    change ~~~(nibble (nibble v)) = _
    rw [nibbleCorrect,nibbleCorrect,← advance_add]
    unfold bitFinal byteUpdate
    rw [show v = (~~~s.x 8) ^^^ b.setWidth 64 from operand_eq ..]
  let ix := s.x 11 &&& ~~~(s.x 8 ^^^ b.setWidth 64)
  let ti := ((s.x 12) + (ix <<< 3)).toNat
  let u := m.word ti ^^^ ((s.x 8 ^^^ ~~~(b.setWidth 64)) >>> 4)
  have ixEq : ix = v &&& 15 := by change s.x 11 &&& _ = _; rw [mask]; exact left
  have tiEq : ti = tableAddress (s.x 12) v := by dsimp [ti]; rw [ixEq]; rfl
  have uEq : u = nibble v := by dsimp [u]; rw [tiEq,start]; exact mid
  constructor
  · change m.word (tableAddress (s.x 12) u) ^^^ ~~~(u >>> 4) = _
    rw [uEq]; exact last
  · rfl
  · rfl
  · rfl
  · rfl
  · change [(tableAddress (s.x 12) u,8),(ti,8),((s.x 10).toNat,1)] ++ s.reads = _
    rw [uEq,tiEq]

end Norito.Release.StreamingRange
