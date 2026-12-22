import SailObserver

/-! The active path of step_byte and the successful byte copies in
step_save. A write at an existing address still appends an event.
Recording success is checked before taking any inverse. -/
namespace NiuePay.CallbackRecorder
open SailObserver
open RetailRunner (octet little)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

structure Buffer where
  used : Nat
  tags : Nat → Nat
  fetch : Nat → Option Nat
  n : Nat
  writes : Bool
  addresses : Nat → Addr
  values : Nat → Nat

def start : Buffer := ⟨0,fun _ => 0,fun _ => none,0,false,fun _ => 0,fun _ => 0⟩

def addTag (q : Buffer) (x : Nat) : Buffer :=
  { q with used := q.used + 1, tags := fun i => if i = q.used then x else q.tags i }

def addFetch (q : Buffer) (k x : Nat) : Buffer :=
  addTag { q with fetch := fun i => if i = k then some x else q.fetch i } k

def addData (q : Buffer) (a : Access) : Buffer :=
  addTag { q with
    n := q.n + 1
    writes := a.writing
    addresses := fun i => if i = q.n then a.address else q.addresses i
    values := fun i => if i = q.n then a.byte else q.values i } (128 + q.n)

def push (pc : Addr) (q : Buffer) (a : Access) : Option Buffer := do
  guard (a.byte < 256 ∧ q.used < 255)
  let offset := (a.address - table).toNat
  let lane := (a.address - pc).toNat
  if offset < 4096 then
    guard (a.writing = false ∧ 4 ≤ offset/8 ∧ offset/8 < 16 ∧ a.byte = desc offset)
    return addTag q offset
  else if lane < 4 then
    guard (a.writing = false ∧ q.fetch lane = none)
    return addFetch q lane a.byte
  else
    guard (q.n < 64 ∧ (q.n = 0 ∨ q.writes = a.writing))
    return addData q a

def run (pc : Addr) : Buffer → List Access → Option Buffer
  | q, [] => some q
  | q, a::xs => do run pc (← push pc q a) xs

/-- Only the prefix already initialized by callbacks must agree with
the file. Each newly initialized cell can be forgotten in reverse order. -/
structure Stored (b : ByteArray) (p : Nat) (q : Buffer) : Prop where
  used : q.used ≤ count b p
  extent : q.n ≤ data b p
  tags : ∀ i, i < q.used → tag b p i = q.tags i
  fetch : ∀ k x, q.fetch k = some x → octet b (p+8+k) = x
  direction : 0 < q.n → octet b (p+14) = q.writes.toNat
  address : ∀ i, i < q.n → little b (payload b p i) 8 = (q.addresses i).toNat
  value : ∀ i, i < q.n → octet b (payload b p i+8) = q.values i

variable {b : ByteArray} {p : Nat} {pc : Addr} {a : Access} {q r : Buffer}
  {xs : List Access} {k x : Nat}

private theorem prior (h : Stored b p (addTag q k)) :
    Stored b p q ∧ tag b p q.used = k := by
  have last := h.tags q.used (Nat.lt_succ_self _)
  refine ⟨⟨Nat.le_of_succ_le h.used,h.extent,?_,h.fetch,h.direction,h.address,h.value⟩,?_⟩
  · intro i hi
    simpa only [addTag,if_neg (Nat.ne_of_lt hi)] using h.tags i (Nat.lt_succ_of_lt hi)
  · simpa only [addTag,if_true] using last

private theorem getFetch (h : Stored b p (addFetch q k x)) (fresh : q.fetch k = none) :
    Stored b p q ∧ octet b (p+8+k) = x ∧ tag b p q.used = k := by
  obtain ⟨seen,last⟩ := prior h
  refine ⟨⟨seen.used,seen.extent,seen.tags,?_,seen.direction,seen.address,seen.value⟩,
    seen.fetch k x (by simp),last⟩
  intro i y got
  have ne : i ≠ k := by rintro rfl; rw [fresh] at got; contradiction
  exact seen.fetch i y (by simp only [if_neg ne,got])

private theorem getData (h : Stored b p (addData q a)) (uniform : q.n = 0 ∨ q.writes = a.writing) :
    Stored b p q ∧ q.n < data b p ∧ tag b p q.used = 128+q.n ∧
      octet b (p+14) = a.writing.toNat ∧
      little b (payload b p q.n) 8 = a.address.toNat ∧ octet b (payload b p q.n+8) = a.byte := by
  obtain ⟨seen,last⟩ := prior h
  have write := seen.direction (Nat.zero_lt_succ _)
  refine ⟨⟨seen.used,Nat.le_of_succ_le seen.extent,seen.tags,seen.fetch,?_,?_,?_⟩,
    seen.extent,last,write,?_,?_⟩
  · intro live
    rcases uniform with zero | eq
    · omega
    · rw [eq]; exact write
  · intro i hi
    simpa only [if_neg (Nat.ne_of_lt hi)] using seen.address i (Nat.lt_succ_of_lt hi)
  · intro i hi
    simpa only [if_neg (Nat.ne_of_lt hi)] using seen.value i (Nat.lt_succ_of_lt hi)
  · simpa using seen.address q.n (Nat.lt_succ_self _)
  · simpa using seen.value q.n (Nat.lt_succ_self _)

private theorem checked {P : Prop} [Decidable P]
    (h : (do guard P; pure q : Option Buffer) = some r) : P ∧ q = r := by
  by_cases yes : P
  · simpa [guard,yes] using h
  · simp [guard,yes,failure] at h

theorem rewind (ok : push pc q a = some r) (out : Stored b p r) :
    Stored b p q ∧ saved b p pc q.used q.n a ∧ r.used = q.used+1 ∧ r.n = advance pc q.n a := by
  unfold push at ok
  obtain ⟨_,guarded,rest⟩ := Option.bind_eq_some_iff.mp ok
  unfold saved advance
  dsimp only at rest ⊢
  split at rest
  · rename_i valid
    rw [if_pos valid,if_pos (Or.inl valid)]
    have okPush := checked rest
    obtain ⟨⟨dir,lo,hi,value⟩,rfl⟩ := okPush
    obtain ⟨before,key⟩ := prior out
    exact ⟨before,⟨dir,lo,hi,value,key⟩,rfl,rfl⟩
  · rename_i other
    rw [if_neg other]
    split at rest
    · rename_i fetch
      rw [if_pos fetch,if_pos (Or.inr fetch)]
      have okPush := checked rest
      obtain ⟨⟨dir,fresh⟩,rfl⟩ := okPush
      obtain ⟨before,byte,key⟩ := getFetch out fresh
      exact ⟨before,⟨dir,byte,key⟩,rfl,rfl⟩
    · rename_i payload
      rw [if_neg payload,if_neg (not_or_intro other payload)]
      have okPush := checked rest
      obtain ⟨⟨bound,dir⟩,rfl⟩ := okPush
      obtain ⟨before,values⟩ := getData out dir
      exact ⟨before,⟨bound,values⟩,rfl,rfl⟩

def Flushed (b : ByteArray) (p : Nat) (q : Buffer) :=
  Stored b p q ∧ count b p = q.used ∧ data b p = q.n

theorem sequence (ok : run pc q xs = some r) (flush : Flushed b p r) :
    Stored b p q ∧ stream b p pc q.used q.n xs := by
  induction xs generalizing q with
  | nil =>
    cases ok
    exact flush
  | cons a xs ih =>
    rw [run] at ok
    obtain ⟨u,one,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨seen,tail⟩ := ih rest
    obtain ⟨prev,h,used,idx⟩ := rewind one seen
    rw [used,idx] at tail
    exact ⟨prev,h,tail⟩

theorem recovered (ok : run pc start xs = some r) (flush : Flushed b p r) :
    (List.range' 0 (count b p)).map (readAt b p pc) = xs ∧ count b p = xs.length := by
  simpa only [start,Nat.sub_zero,Nat.zero_add] using recover (sequence ok flush).2

theorem injective {ys : List Access} {r' : Buffer}
    (ok : run pc start xs = some r) (flush : Flushed b p r)
    (ok' : run pc start ys = some r') (flush' : Flushed b p r') : xs = ys :=
  (recovered ok flush).1.symm.trans (recovered ok' flush').1

theorem packet {states : Nat → RetailRunner.State} {fixed : SegmentRetail.Bytes}
    {i : Nat} (execution : RetailPacket.Run b states fixed) (pos : i < 20069979)
    {now : Nat → Nat} (scan : bank b (states i) now)
    (callbacks : run (BitVec.ofNat 64 (states i).pc) start xs = some r)
    (bytes : Flushed b (states i).pos r) :
    ∃ w eff, RetailPacket.Valid b (states i) (states (i+1)) i w eff ∧
      (∀ k, k < 97 → now k =
        RetailDelta.unpacked (RetailDecode.updated eff.writes (RetailBackend.values (states i).regs)) k) ∧
      (List.range' 0 (count b (states i).pos)).map
        (readAt b (states i).pos (BitVec.ofNat 64 (states i).pc)) = xs :=
  SailObserver.packet execution pos scan (sequence callbacks bytes).2

def rejected (pc : Addr) (q : Buffer) (xs : List Access) := (run pc q xs).isNone

def same : Access := ⟨5,7,true⟩
def fetch : Access := ⟨0x1000,42,false⟩

theorem controls :
    rejected 0x1000 start [fetch,fetch] = true ∧
    rejected 0x1000 start [same,{same with writing := false}] = true ∧
    rejected 0x1000 start [{same with byte := 256}] = true ∧
    rejected 0x1000 start [⟨table+32,0xc0,false⟩] = true ∧
    rejected 0x1000 start [⟨table+32,0xc1,true⟩] = true ∧
    rejected 0x1000 {start with used := 255} [same] = true ∧
    rejected 0x1000 {start with n := 64} [same] = true ∧
    (run 0x1000 start [⟨table+32,0xc1,false⟩,fetch,same,same]).map
      (fun q => (q.used, q.n, (List.range q.used).map q.tags)) = some (4,2,[32,0,128,129]) :=
  by decide +kernel

#print axioms rewind
#print axioms sequence
#print axioms recovered
#print axioms injective
#print axioms packet
#print axioms controls
end NiuePay.CallbackRecorder
