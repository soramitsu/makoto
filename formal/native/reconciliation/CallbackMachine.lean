import CallbackBank

/-! Represent the active observer's unsigned descriptor calculation,
fetch mask and byte capacity. A successful flush requires four distinct
fetch lanes. Buffer.fetch retains the value for each initialized lane. -/
namespace NiuePay.CallbackMachine
open SailObserver CallbackRecorder
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

abbrev Flags := BitVec 32

def descriptor (off : Nat) : Nat :=
  let offset : Addr := BitVec.ofNat 64 off
  let i := offset / 8
  let value := (i <<< 30) ||| 0x741 ||| (1 <<< 53) ||| (if i = 4 then 0x80 else 1 <<< 54)
  ((value >>> (8 * (offset % 8)).toNat) &&& 255).toNat

theorem unsigned (off : Nat) (small : off < 128) : descriptor off = desc off := by
  have all : ∀ i : Fin 128, descriptor i.val = desc i.val := by decide +kernel
  exact all ⟨off,small⟩

def bits (a b c d : Bool) : Flags :=
  BitVec.ofNat 32 (a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat)

def mask (q : Buffer) : Flags :=
  bits (q.fetch 0).isSome (q.fetch 1).isSome (q.fetch 2).isSome (q.fetch 3).isSome

def flag (i : Nat) : Flags := 1 <<< i

def opened (q : Buffer) := (q,mask q)

theorem full (q : Buffer) : mask q = 15 ↔ ∀ i : Fin 4, (q.fetch i.val).isSome = true := by
  have all : ∀ a b c d, bits a b c d = 15 ↔ a ∧ b ∧ c ∧ d := by decide +kernel
  rw [mask,all]
  constructor
  · rintro ⟨h0,h1,h2,h3⟩ ⟨i,h⟩
    have small : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases small with rfl|rfl|rfl|rfl <;> assumption
  · intro h
    exact ⟨h 0,h 1,h 2,h 3⟩

theorem untouched (q : Buffer) (k : Nat) (small : k < 4) :
    mask q &&& flag k = 0 ↔ q.fetch k = none := by
  have all : ∀ a b c d, ∀ i : Fin 4,
      bits a b c d &&& flag i.val = 0 ↔ [a,b,c,d][i.val]? = some false := by decide +kernel
  rw [mask,all _ _ _ _ ⟨k,small⟩]
  have each : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases each with rfl|rfl|rfl|rfl <;> simp

theorem inserted (q : Buffer) (k v : Nat) (small : k < 4) :
    mask q ||| flag k = mask (addFetch q k v) := by
  have all : ∀ a b c d, ∀ i : Fin 4,
      bits a b c d ||| flag i.val = bits (if i.val = 0 then true else a)
        (if i.val = 1 then true else b) (if i.val = 2 then true else c)
        (if i.val = 3 then true else d) := by decide +kernel
  rw [mask,all _ _ _ _ ⟨k,small⟩]
  simp only [mask,addFetch,addTag]
  have each : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases each with rfl|rfl|rfl|rfl <;> simp

def byte (pc : Addr) (q : Buffer) (seen : Flags) (a : Access) : Option (Buffer × Flags) := do
  guard (a.byte < 256 ∧ q.used < 255)
  let off := (a.address - table).toNat
  let i := off / 8
  let lane := (a.address - pc).toNat
  if off < 4096 then
    guard (a.writing = false ∧ 4 ≤ i ∧ i < 16 ∧ a.byte = descriptor off)
    return (addTag q off,seen)
  else if lane < 4 then
    guard (a.writing = false ∧ seen &&& flag lane = 0)
    return (addFetch q lane a.byte,seen ||| flag lane)
  else
    guard (q.n < 64 ∧ (q.n = 0 ∨ q.writes = a.writing))
    return (addData q a,seen)

theorem one (pc : Addr) (q : Buffer) (a : Access) :
    byte pc q (mask q) a = (push pc q a).map opened := by
  unfold byte push
  by_cases room : a.byte < 256 ∧ q.used < 255
  · simp only [guard,if_pos room,bind,Option.bind_some,Option.pure_def]
    split
    · by_cases small : (a.address - table).toNat < 128
      · rw [unsigned _ small]
        split <;> rfl
      · have large : ¬ (a.address - table).toNat / 8 < 16 := by omega
        simp only [large,false_and,and_false,if_false]
        rfl
    · split
      · rename_i lane
        simp only [untouched _ _ lane,inserted _ _ a.byte lane]
        split <;> rfl
      · split <;> rfl
  · simp [guard,room,failure]

def collect (pc : Addr) : Buffer × Flags → List Access → Option (Buffer × Flags)
  | q, [] => some q
  | (q,seen), a::xs => do collect pc (← byte pc q seen a) xs

theorem all (pc : Addr) (q : Buffer) (xs : List Access) :
    collect pc (opened q) xs = (run pc q xs).map opened := by
  induction xs generalizing q with
  | nil => rfl
  | cons a xs ih =>
    rw [show collect pc (opened q) (a::xs) =
          (byte pc q (mask q) a).bind (fun r => collect pc r xs) from rfl,one,run]
    cases h : push pc q a with
    | none => rfl
    | some u => exact ih u

def Space (q : Buffer) :=
  q.used ≤ 255 ∧ q.n ≤ 64 ∧ ∀ i, i < q.used → q.tags i < 256

private theorem tagFits {q : Buffer} {k : Nat} (old : Space q)
    (slot : q.used < 255) (tagOk : k < 256) : Space (addTag q k) := by
  refine ⟨slot,old.2.1,?_⟩
  intro i small
  change i < q.used+1 at small
  simp only [addTag]
  split
  · exact tagOk
  · apply old.2.2; omega

theorem fits {pc : Addr} {q r : Buffer} {a : Access}
    (old : Space q) (ok : push pc q a = some r) : Space r := by
  unfold push at ok
  by_cases room : a.byte < 256 ∧ q.used < 255
  · simp only [guard,if_pos room,bind,Option.bind_some,Option.pure_def] at ok
    split at ok
    · split at ok
      · rename_i accepted
        cases ok
        exact tagFits old room.2 (by omega)
      · contradiction
    · split at ok
      · rename_i lane
        split at ok
        · cases ok
          exact tagFits old room.2 (by omega)
        · contradiction
      · split at ok
        · rename_i yes
          cases ok
          exact tagFits ⟨old.1,yes.1,old.2.2⟩ room.2 (by omega)
        · contradiction
  · simp [guard,room,failure] at ok

theorem capacity {pc : Addr} {q r : Buffer} {xs : List Access}
    (old : Space q) (ok : run pc q xs = some r) : Space r := by
  induction xs generalizing q with
  | nil => cases ok; exact old
  | cons a xs ih =>
    rw [run] at ok
    obtain ⟨_,first,tail⟩ := Option.bind_eq_some_iff.mp ok
    exact ih (fits old first) tail

def save (pc : Addr) (xs : List Access) : Option Buffer := do
  let (q,seen) ← collect pc (start,0) xs
  guard (seen = 15)
  return q

theorem successful {pc : Addr} {xs : List Access} {q : Buffer} :
    save pc xs = some q ↔ run pc start xs = some q ∧
      ∀ i : Fin 4, (q.fetch i.val).isSome = true := by
  unfold save
  rw [show (start,(0 : Flags)) = opened start from rfl,all,← full]
  cases r : run pc start xs with
  | none => simp
  | some t =>
    by_cases good : mask t = 15
    · simp [opened,guard,good]
      exact fun eq => eq ▸ good
    · simp only [opened,Option.map_some,Option.bind_eq_bind,Option.bind_some,guard,if_neg good,Option.some.injEq]
      constructor
      · intro h; contradiction
      · rintro ⟨rfl,eq⟩
        exact False.elim (good eq)

theorem bounds {pc : Addr} {xs : List Access} {q : Buffer}
    (h : save pc xs = some q) (s : RetailRunner.State) (now : CallbackBank.Slots) :
    Space q ∧ (CallbackBank.capture s now).2.length < 256 ∧
      16 + q.used + 9*q.n + 9*(CallbackBank.capture s now).2.length ≤
      16+255+9*(64+97) := by
  have room := capacity (show Space start by simp [Space,start]) (successful.mp h).1
  have bound := (CallbackBank.refreshed s now 0 (by decide)).2
  refine ⟨room,by omega,?_⟩
  obtain ⟨tags,n,_⟩ := room
  omega

theorem packet {b : ByteArray} {now : CallbackBank.Slots} {states : Nat → RetailRunner.State}
    {fixed : SegmentRetail.Bytes} {i : Nat} {xs : List Access} {q : Buffer}
    (trajectory : RetailPacket.Run b states fixed) (position : i < 20069979)
    (copies : CallbackBank.Written b (states i) (CallbackBank.capture (states i) now).2)
    (ok : save (BitVec.ofNat 64 (states i).pc) xs = some q)
    (copied : Flushed b (states i).pos q) :
    ∃ w eff, RetailPacket.Valid b (states i) (states (i+1)) i w eff ∧
      (∀ k, k < 97 → now k =
        RetailDelta.unpacked (RetailDecode.updated eff.writes (RetailBackend.values (states i).regs)) k) ∧
      (List.range' 0 (count b (states i).pos)).map
        (readAt b (states i).pos (BitVec.ofNat 64 (states i).pc)) = xs :=
  CallbackBank.packet trajectory position copies (successful.mp ok).1 copied

#print axioms unsigned
#print axioms full
#print axioms untouched
#print axioms inserted
#print axioms one
#print axioms all
#print axioms fits
#print axioms capacity
#print axioms successful
#print axioms bounds
#print axioms packet
end NiuePay.CallbackMachine
