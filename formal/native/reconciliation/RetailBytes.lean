import RetailDecode

/-! The byte-array implementation used by the native replay. Successful
writes cannot add mappings. The read-back theorem includes addresses in
other regions and addresses outside the initialized spans. -/
namespace NiuePay.RetailBytes
open RetailDecode
set_option autoImplicit false

structure Region where
  lo : Nat
  bytes : ByteArray
  deriving Inhabited

abbrev Image := Array Region

def region (p : Nat) : Nat :=
  if p < 0x200000000 then 4
  else if p < 0x300000000 then 5 + ((p-0x201000000) >>> 24)
  else if p < 0x320000000 then 0
  else if p < 0x320002000 then 2
  else if p < 0x330000000 then 3 else 1

def readByte (m : Image) (a : Nat) : Option UInt8 :=
  match m[region a]? with
  | none => none
  | some obj => if obj.lo ≤ a then obj.bytes[a-obj.lo]? else none

def load (m : Image) : Memory := fun a => (readByte m (a % 2^64)).map UInt8.toNat

def writeByte (m : Image) (a : Nat) (x : UInt8) : Option Image :=
  if h : region a < m.size then
    let obj := m[region a]
    if obj.lo ≤ a then
      if hi : a-obj.lo < obj.bytes.size then
        some (m.set (region a) ⟨obj.lo,obj.bytes.set (a-obj.lo) x hi⟩)
      else none
    else none
  else none

theorem byteSet (b : ByteArray) (i j : Nat) (h : i < b.size) (x : UInt8) :
    (b.set i x h)[j]? = if j = i then some x else b[j]? := by
  change (b.set i x h).data[j]? = if j = i then some x else b.data[j]?
  rw [ByteArray.data_set,Array.getElem?_set]
  simp [eq_comm]

theorem stores {m n : Image} {a : Nat} {x : UInt8} (ok : writeByte m a x = some n) :
    (readByte m a).isSome ∧ n.size = m.size ∧
    ∀ b, readByte n b = if b = a then some x else readByte m b := by
  unfold writeByte at ok
  split at ok <;> try contradiction
  rename_i hr
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i hl
  split at ok <;> try contradiction
  rename_i hi
  cases ok
  refine ⟨by simp [readByte,hr,hl,hi],by simp,?_⟩
  intro b
  by_cases same : region a = region b
  · simp only [readByte,Array.getElem?_set,← same,Array.getElem?_eq_getElem hr,↓reduceIte]
    split
    · simp only [byteSet, show b-m[region a].lo = a-m[region a].lo ↔ b = a by omega]
    · rw [if_neg (by omega : b ≠ a)]
  · have off : b ≠ a := fun eq => same (congrArg region eq.symm)
    simp [readByte,same,off]

structure Request where
  writing : Bool
  address : Nat
  value : UInt8

def request (t : Transfer) (i : Nat) : Request :=
  let j := addressOffset t i
  ⟨t.store,t.address+j,(t.value >>> (8*j)).toUInt8⟩

def requests : Option Transfer → List Request
  | none => []
  | some t => (List.range t.bytes).map (request t)

def transact (m : Image) (e : Request) : Option Image :=
  if e.address < 2^64 then
    if e.writing then writeByte m e.address e.value
    else if readByte m e.address = some e.value then some m else none
  else none

def perform (m : Image) (data : Option Transfer) : Option Image :=
  (requests data).foldlM transact m

end NiuePay.RetailBytes

#print axioms NiuePay.RetailBytes.byteSet
#print axioms NiuePay.RetailBytes.stores
