import LinkedReturn

/-! Execute the closure through its first argument setup. Offsets in
the store log are 64-bit slots relative to the allocated frame. Its
capture load occurs after zeroing, and X20 is read back from memory. -/
namespace NiuePay.A64.Residual.Transfer
open NiuePay.Batch Bytes Stores
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def start (x : Regs) := x 31 - 176
def blank : Totals := ⟨0,0,0,0,0,0,0,0,0,0,0,0⟩
def slots := [16,17,18,19,20,21,8,9,10,11,4,5,6,7,0,1,2,3]

def content (x : Regs) (header : Word) (i : Nat) :=
  if i < 12 then (0 : Word) else if i = 14 then header else x (savedReg (i-16))

def init (x : Regs) (m : Memory) (header : Word) :=
  flush m (start x) ((slots ++ [14]).map fun j => ⟨j, content x header j⟩)

def external (base p : Word) :=
  p.toNat < base.toNat ∨ base.toNat + 176 ≤ p.toNat

structure Input (x : Regs) (m : Memory) (header : Word) : Prop where
  fit : 880 ≤ (x 31).toNat
  aligned : (x 31).toNat % 16 = 0
  capture : Arguments.AtWord m (x 0) 0 header
  captureFit : (x 0).toNat + 8 ≤ 2^64
  captureAligned : (x 0).toNat % 8 = 0
  away : (x 0).toNat + 8 ≤ (start x).toNat ∨ (x 31).toNat ≤ (x 0).toNat

variable {x : Regs} {m : Memory} {header base : Word}

theorem span (f : Input x m header) :
    (start x).toNat + 176 = (x 31).toNat ∧ (start x).toNat % 16 = 0 ∧
    704 ≤ (start x).toNat := by
  have fit := f.fit
  have aligned := f.aligned
  unfold start
  rw [BitVec.toNat_sub]
  rw [show (176 : Word).toNat = 176 by rfl]
  omega

private theorem locate (room : base.toNat + 176 ≤ 2^64) (j : Nat) (small : j < 22) :
    (slotAddress base j).toNat = base.toNat + 8*j := by
  rw [slotAddress, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8*j < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]

private theorem lookup (room : base.toNat + 176 ≤ 2^64) (vals : Nat → Word)
    (js : List Nat) (fit : ∀ i ∈ js, i < 22) (j k : Nat) (hj : j < 22) (hk : k < 8) :
    flush m base (js.map fun i => ⟨i, vals i⟩) (Stores.address base j k) =
      if j ∈ js then some (lane (vals j) k) else m (Stores.address base j k) := by
  have addr : (Stores.address base j k).toNat = base.toNat + 8*j + k := by
    rw [Stores.address, BitVec.toNat_add, locate room _ hj, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show k < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  induction js generalizing m with
  | nil => rw [if_neg (by simp)]; rfl
  | cons i rest ih =>
    have hi := fit i (by simp)
    rw [List.map_cons, show ∀ a xs, flush m base (a::xs) = flush (store base m a) base xs
      from fun _ _ => rfl, ih (fun n h => fit n (List.mem_cons_of_mem i h))]
    by_cases member : j ∈ rest
    · simp only [List.mem_cons, member, or_true, if_true]
    · rw [if_neg member, store]
      simp only [List.mem_cons, member, or_false, locate room i hi, addr]
      by_cases same : j = i
      · subst i
        rw [if_pos (by omega), Nat.add_sub_cancel_left, if_pos rfl]
      · rw [if_neg (by omega), if_neg same]

private theorem unchanged (room : base.toNat + 176 ≤ 2^64)
    (xs : Log) (fit : ∀ item ∈ xs, item.slot < 22) {p : Word} (away : external base p) :
    flush m base xs p = m p := by
  unfold external at away
  induction xs generalizing m with
  | nil => rfl
  | cons v rest ih =>
    have hv := fit v (by simp)
    change flush (store base m v) base rest p = _
    rw [ih (fun i h => fit i (List.mem_cons_of_mem v h)), store, locate room _ hv, if_neg (by omega)]

private theorem bound : ∀ i ∈ slots ++ [14], i < 22 := by decide

theorem initialized (f : Input x m header) :
    RecordAt (init x m header) (start x) blank ∧ Saved (init x m header) (start x) x ∧
    readWord (init x m header) (start x) 14 = some header ∧
    ∀ q, external (start x) q → init x m header q = m q := by
  obtain ⟨size, aligned, _⟩ := span f
  have room : (start x).toNat + 176 ≤ 2^64 := by omega
  have get := lookup (m := m) room (content x header) _ bound
  refine ⟨⟨by omega, by omega, ?_⟩, ?_, ?_, ?_⟩
  · intro j k hj hk
    have member : j ∈ slots ++ [14] := by simp [slots]; omega
    rw [init, get j k (by omega) hk, if_pos member]
    have zero : Entry.opening blank j = 0 := by
      unfold Entry.opening blank
      split <;> rfl
    rw [zero, content, if_pos hj]
  · intro i hi k hk
    have member : 16+i ∈ slots ++ [14] := by simp [slots]; omega
    rw [init, get (16+i) k (by omega) hk, if_pos member, content, if_neg (by omega),
      if_neg (by omega), Nat.add_sub_cancel_left]
  · apply littleEndian
    intro k hk
    rw [init, get 14 k (by decide) hk, if_pos (by decide)]
    rfl
  · intro q away
    apply unchanged room _ _ away
    intro v h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact bound i hi

structure Begin where
  x : Regs
  mem : Memory

private def set (x : Regs) (r : Nat) (v : Word) : Regs := fun k => if k == r then v else x k

-- Pair stores are always SP-relative here. The signed scalar FP offset
-- is accepted only when it maps exactly onto slot 14.
def prologue (m : Memory) : List Nat → Regs → Log → Bool → Option Begin
  | [], y, ws, _ => some ⟨y, flush m (y 31) ws⟩
  | w::rest, y, ws, clear =>
    let a := w % 32
    let b := w / 32 % 32
    let c := w / 1024 % 32
    let k := w / 32768 % 128
    let d := BitVec.ofNat 64 (w / 1024 % 4096)
    let next := fun z => prologue m rest z ws clear
    if w / 0x400000 == 0xd1000000 / 0x400000 then next (set y a (y b - d))
    else if w / 0x400000 == 0x91000000 / 0x400000 then next (set y a (y b + d))
    else if w / 0x400000 == 0xa9000000 / 0x400000 && b == 31 && k < 64 && a != 31 && c != 31 then
      prologue m rest y (ws ++ [⟨k,y a⟩,⟨k+1,y c⟩]) clear
    else if w == 0xaa0803f3 then next (set y 19 (y 8))
    else if w == 0x6f00e400 then prologue m rest y ws true
    else if w == 0xad0003e0 + k*32768 && k < 64 && clear then
      prologue m rest y (ws ++ [⟨2*k,0⟩,⟨2*k+1,0⟩,⟨2*k+2,0⟩,⟨2*k+3,0⟩]) clear
    else if w == 0xf9400008 then do next (set y 8 (← readWord (flush m (y 31) ws) (y 0) 0))
    else if w == 0xf81d03a8 then do
      guard (y 29 - 48 = slotAddress (y 31) 14)
      prologue m rest y (ws ++ [⟨14,y 8⟩]) clear
    else if w == 0xf85d03b4 then do
      guard (y 29 - 48 = slotAddress (y 31) 14)
      next (set y 20 (← readWord (flush m (y 31) ws) (y 31) 14))
    else none

def stage (x : Regs) (captured header : Word) :=
  let sp := start x
  let y := set (set (set x 31 sp) 29 (sp+160)) 19 (x 8)
  set (set (set y 8 captured) 8 (sp+160-48)) 20 header

def started (x : Regs) (header : Word) := stage x header header

def begin (x : Regs) (m : Memory) :=
  prologue m (Mach.closureWords.take 14) x [] false

theorem measured (f : Input x m header) :
    begin x m = some ⟨started x header, init x m header⟩ := by
  let early := slots.map fun j => (⟨j,content x 0 j⟩ : Store)
  have size := (span f).1
  have away := f.away
  have room : (start x).toNat + 176 ≤ 2^64 := by omega
  have first : readWord (flush m (start x) early) (x 0) 0 = some header := by
    apply littleEndian
    intro k hk
    have fit := f.captureFit
    have addr : (Stores.address (x 0) 0 k).toNat = (x 0).toNat + k := by
      change (x 0 + (0#64) + BitVec.ofNat 64 k).toNat = _
      rw [BitVec.add_zero, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64), Nat.mod_eq_of_lt (by omega)]
    rw [unchanged room early, f.capture k hk]
    · intro v h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      exact bound j (List.mem_append_left _ hj)
    · unfold external
      omega
  have pos : start x + 160 - 48 = slotAddress (start x) 14 := by
    rw [slotAddress, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have second := (initialized f).2.2.1
  change (do
    let v ← readWord (flush m (start x) early) (x 0) 0
    guard (start x + 160 - 48 = slotAddress (start x) 14)
    guard (start x + 160 - 48 = slotAddress (start x) 14)
    let q ← readWord (flush m (start x) (early ++ [(⟨14,v⟩ : Store)])) (start x) 14
    return (⟨stage x v q, flush m (start x) (early ++ [(⟨14,v⟩ : Store)])⟩ : Begin)) = _
  rw [first]
  simp only [Option.bind_eq_bind, Option.bind_some, guard, if_pos pos]
  change (do
    let q ← readWord (init x m header) (start x) 14
    return (⟨stage x header q, init x m header⟩ : Begin)) = _
  rw [second]
  rfl

#print axioms span
#print axioms initialized
#print axioms measured
end NiuePay.A64.Residual.Transfer
