import RetailPacket

/-! Losslessness of the active step_stream.h packet format. Model a
successful save by the individual byte writes required by each callback
and by the final register comparison. Keep the successful C calls, the
little-endian memcpy operations, and fidelity of bank sampling as explicit
premises. In particular the direction byte is shared by *all* data events.
A repeated physical byte never disappears from the sequence. -/
namespace NiuePay.SailObserver
open RetailRunner (octet little State)
open RetailPacket (first size Valid)
open RetailDelta (unpacked)
open RetailBackend (values)
open RetailDecode (Effect updated)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

abbrev Addr := BitVec 64
structure Access where
  address : Addr
  byte : Nat
  writing : Bool
  deriving DecidableEq, Repr

def table : Addr := 0x40000000

def desc (offset : Nat) :=
  let i := offset/8
  let value := (i <<< 30) ||| 0x741 ||| (1 <<< 53) ||| (if i = 4 then 0x80 else 1 <<< 54)
  (value >>> (8*(offset%8))) &&& 255

def count (b : ByteArray) (p : Nat) := octet b (p+12)
def data (b : ByteArray) (p : Nat) := octet b (p+13)
def tag (b : ByteArray) (p i : Nat) := octet b (p+16+i)
def payload (b : ByteArray) (p j : Nat) := p+16+count b p+9*j

/-- C uses uint64_t subtraction. The first two arms omit the address
from the wire. A descriptor byte is checked but also omitted. -/
def saved (b : ByteArray) (p : Nat) (pc : Addr) (i j : Nat) (a : Access) : Prop :=
  let off := (a.address-table).toNat
  let k := (a.address-pc).toNat
  if off < 4096 then
    a.writing = false ∧ 4 ≤ off/8 ∧ off/8 < 16 ∧ a.byte = desc off ∧ tag b p i = off
  else if k < 4 then
    a.writing = false ∧ octet b (p+8+k) = a.byte ∧ tag b p i = k
  else
    j < 64 ∧ j < data b p ∧ tag b p i = 128+j ∧ octet b (p+14) = a.writing.toNat ∧
    little b (payload b p j) 8 = a.address.toNat ∧ octet b (payload b p j+8) = a.byte

def advance (pc : Addr) (j : Nat) (a : Access) :=
  if (a.address-table).toNat < 4096 ∨ (a.address-pc).toNat < 4 then j else j+1

def stream (b : ByteArray) (p : Nat) (pc : Addr) : Nat → Nat → List Access → Prop
  | i, j, [] => count b p = i ∧ data b p = j
  | i, j, a::xs => saved b p pc i j a ∧ stream b p pc (i+1) (advance pc j a) xs

/-- The inverse uses the tag alone to select the address, value and
direction. It never reads the proposed callback or an instruction model. -/
def readAt (b : ByteArray) (p : Nat) (pc : Addr) (i : Nat) : Access :=
  let k := tag b p i
  if k < 4 then ⟨pc + BitVec.ofNat 64 k,octet b (p+8+k),false⟩
  else if k < 128 then ⟨table + BitVec.ofNat 64 k,desc k,false⟩
  else
    let addr := payload b p (k-128)
    ⟨BitVec.ofNat 64 (little b addr 8),octet b (addr+8),octet b (p+14) == 1⟩

variable {b : ByteArray} {p i j : Nat} {pc : Addr} {a : Access} {xs ys : List Access}

theorem inverse (ok : saved b p pc i j a) : readAt b p pc i = a := by
  unfold saved at ok
  dsimp only at ok
  unfold readAt
  dsimp only
  split at ok
  · obtain ⟨dir,lo,hi,val,key⟩ := ok
    rw [key,if_neg (by omega),if_pos (by omega),BitVec.ofNat_toNat,← dir,← val]
    congr 1
    rw [BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel]
  · split at ok
    · rename_i _ small
      obtain ⟨dir,val,key⟩ := ok
      rw [key,if_pos small,BitVec.ofNat_toNat,← dir,val]
      congr 1
      rw [BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel]
    · obtain ⟨_,_,key,dir,addr,val⟩ := ok
      rw [key,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left,addr,val,dir,
        BitVec.ofNat_toNat]
      cases a with
      | mk _ _ writing => cases writing <;> rfl

theorem recover (ok : stream b p pc i j xs) :
    (List.range' i (count b p - i)).map (readAt b p pc) = xs ∧ count b p = i+xs.length := by
  induction xs generalizing i j with
  | nil =>
    rw [stream] at ok
    simp [ok.1]
  | cons a xs ih =>
    rw [stream] at ok
    obtain ⟨rest,len⟩ := ih ok.2
    rw [show count b p - i = (count b p - (i+1))+1 by omega,
      List.range'_succ,List.map_cons,inverse ok.1,rest,List.length_cons]
    exact ⟨rfl,by omega⟩

theorem unique (left : stream b p pc 0 0 xs) (right : stream b p pc 0 0 ys) : xs = ys :=
  (recover left).1.symm.trans (recover right).1

variable {s t : State} {idx word : Nat} {e : Effect}

/-- The final bank scan emits each changed slot and stores its new value.
Even the reverse implication only concerns the emitted slots. -/
def bank (b : ByteArray) (s : State) (now : Nat → Nat) : Prop :=
  ∀ k, k < 97 →
    (unpacked (values s.regs) k ≠ now k ↔ ∃ i, i < size b s ∧ octet b (first b s + 9*i) = k) ∧
    ∀ i, i < size b s → octet b (first b s + 9*i) = k → little b (first b s + 9*i + 1) 8 = now k

theorem canonical (valid : Valid b s t idx word e) :
    bank b s (unpacked (updated e.writes (values s.regs))) := by
  obtain ⟨_,len,all,changed⟩ := RetailPacket.exact valid
  intro k _
  refine ⟨changed k,?_⟩
  intro n hn key
  rw [len] at hn
  obtain ⟨_,name,after⟩ := all n _ (List.getElem?_eq_getElem hn)
  rw [← key,name]
  exact after

/-- Every sampled visible slot is determined, including slots which
have no corresponding byte in the packet. -/
theorem slots (valid : Valid b s t idx word e) {now : Nat → Nat} (scan : bank b s now)
    (k : Nat) (small : k < 97) :
    now k = unpacked (updated e.writes (values s.regs)) k := by
  obtain ⟨changed,after⟩ := canonical valid k small
  obtain ⟨diff,value⟩ := scan k small
  by_cases hit : ∃ i, i < size b s ∧ octet b (first b s + 9*i) = k
  · obtain ⟨n,hn,key⟩ := hit
    exact (value n hn key).symm.trans (after n hn key)
  · have old : unpacked (values s.regs) k = now k := Classical.byContradiction (mt diff.mp hit)
    rw [← old]
    exact Classical.byContradiction (mt changed.mp hit)

/-- The file bounds in accepted packets cover every tag and all nine
bytes of each payload. Thus octet's out-of-range default is irrelevant. -/
theorem bounds (valid : Valid b s t idx word e) :
    s.pos+16+count b s.pos ≤ b.size ∧
      ∀ j, j < data b s.pos → payload b s.pos j + 9 ≤ b.size := by
  have h := valid.limit
  rw [valid.length,first] at h
  simp only [count,data,payload]
  constructor
  · omega
  · intro j hj
    omega

theorem packet {states : Nat → State} {fixed : SegmentRetail.Bytes} (run : RetailPacket.Run b states fixed) (hi : i < 20069979)
    {now : Nat → Nat} (scan : bank b (states i) now)
    (log : stream b (states i).pos (BitVec.ofNat 64 (states i).pc) 0 0 xs) :
    ∃ w eff, Valid b (states i) (states (i+1)) i w eff ∧
      (∀ k, k < 97 → now k = unpacked (updated eff.writes (values (states i).regs)) k) ∧
      (List.range' 0 (count b (states i).pos)).map
        (readAt b (states i).pos (BitVec.ofNat 64 (states i).pc)) = xs := by
  obtain ⟨w,eff,valid⟩ := RetailPacket.sound (run.next i hi)
  exact ⟨w,eff,valid,slots valid scan,by simpa using (recover log).1⟩

/-- Synthetic record with one descriptor, one fetch and two identical
physical writes. The second payload is independent of the first. -/
def sample : ByteArray := ⟨#[0,0,0,0,0,0,0,0,42,0,0,0,4,2,1,0,32,0,128,129,
  5,0,0,0,0,0,0,0,7,5,0,0,0,0,0,0,0,7]⟩

theorem controls :
    (List.range 4).map (readAt sample 0 0x1000) =
      [⟨table+32,0xc1,false⟩,⟨0x1000,42,false⟩,⟨5,7,true⟩,⟨5,7,true⟩] ∧
    readAt (sample.set! 37 8) 0 0x1000 2 = ⟨5,7,true⟩ ∧
    readAt (sample.set! 37 8) 0 0x1000 3 = ⟨5,8,true⟩ ∧
    readAt (sample.set! 14 0) 0 0x1000 2 = ⟨5,7,false⟩ := by decide +kernel

#print axioms inverse
#print axioms recover
#print axioms unique
#print axioms canonical
#print axioms slots
#print axioms bounds
#print axioms packet
#print axioms controls
end NiuePay.SailObserver
