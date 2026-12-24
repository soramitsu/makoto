import HeapReserve

/-! Vector storage for the process helper. The allocation generation is
a logical name scoped to one owner. Pointer bits alone confer no access.
The encoded prefix includes the element padding, the backing allocation
also includes any unused capacity. -/
namespace Makoto.S1.Heap.Reservation
open NativeProof
open NativeProof.ByteReserve (Block Word)
open Contracts Schema

structure Storage where
  generation : Nat
  block : Block

def permits (b : Storage) (generation i : Nat) :=
  generation = b.generation ∧ i < b.block.bytes.length

def replace (b : Storage) (size fresh : Nat) : Storage :=
  ⟨b.generation+1,b.block.reallocated size fresh⟩

def release (b : Storage) : Storage := ⟨b.generation+1,⟨none,0,[]⟩⟩

def grow (b : Storage) (len cap n stride : Word) (grant : Bool) (fresh : Nat) : Storage :=
  match WideReserve.nativePlan len cap n stride with
  | .fits | .refuse => b
  | .request next =>
    if grant then replace b (BitVec.ofNat 64 next * stride).toNat fresh else b

variable {α : Type} {xs : List α} {len cap n stride : Word}
    {b : Storage} {encode : α → List UInt8}

structure Represents (encode : α → List UInt8) (xs : List α) (cap stride : Nat)
    (b : Storage) : Prop where
  valid : b.block.valid
  reserved : b.block.bytes.length = cap*stride
  length : b.block.len = xs.length*stride
  contents : b.block.bytes.take b.block.len = xs.flatMap encode

theorem stale (b : Storage) (size fresh i : Nat) :
    ¬ permits (replace b size fresh) b.generation i := by
  intro h
  exact Nat.ne_of_lt (Nat.lt_succ_self _) h.1

theorem dead (b : Storage) (g i : Nat) : ¬ permits (release b) g i :=
  fun h => Nat.not_lt_zero i h.2

theorem fits {c d : Nat} (rep : Represents encode xs c d b) {j i : Nat}
    (elem : j < xs.length) (offset : i < d) : permits b b.generation (j*d+i) := by
  refine ⟨rfl,?_⟩
  have le := Nat.mul_le_mul_right d elem
  have safe := rep.valid.1
  rw [rep.length] at safe
  rw [Nat.succ_mul] at le
  omega

/-- A successful growth copies the entire old allocation. An old
generation is invalid even if fresh has identical pointer bits. -/
structure Changed (b c : Storage) : Prop where
  epoch : c.generation = b.generation+1
  larger : b.block.bytes.length < c.block.bytes.length
  copied : c.block.bytes.take b.block.bytes.length = b.block.bytes
  invalid : ∀ i, ¬ permits c b.generation i

theorem changed {next : Nat} (ordered : len ≤ cap) (size : stride ≠ 0)
    (rep : Represents encode xs cap.toNat stride.toNat b)
    (h : WideReserve.nativePlan len cap n stride = .request next) (fresh : Nat) :
    let c := replace b (BitVec.ofNat 64 next * stride).toNat fresh
    Represents encode xs next stride.toNat c ∧ Changed b c := by
  obtain ⟨_,bytes,growth,_⟩ := WideReserve.requestBytes ordered size h
  rw [← rep.reserved] at growth
  obtain ⟨ok,copy,_⟩ := WideReserve.storage ordered size h b.block rep.valid rep.reserved fresh
  dsimp only [replace]
  have lenEq : (b.block.reallocated (BitVec.ofNat 64 next * stride).toNat fresh).bytes.length =
      next * stride.toNat := by
    rw [copy,List.length_append,List.length_replicate,bytes]
    omega
  refine ⟨⟨ok,lenEq,rep.length,?_⟩,⟨rfl,?_,?_,stale b _ fresh⟩⟩
  · change (_ : List UInt8).take b.block.len = _
    rw [copy,List.take_append_of_le_length rep.valid.1,rep.contents]
  · rw [lenEq]
    exact growth
  · rw [copy,List.take_left]

theorem preserve (ordered : len ≤ cap) (size : stride ≠ 0)
    (rep : Represents encode xs cap.toNat stride.toNat b) (yes : Bool) (fresh : Nat) :
    let c := grow b len cap n stride yes fresh
    let r := WideReserve.reserve len cap n stride yes
    Represents encode xs r.state stride.toNat c ∧
      (c = b ∨ Changed b c) ∧ (r.ok = false → c = b) := by
  unfold grow WideReserve.reserve
  cases h : WideReserve.nativePlan len cap n stride with
  | fits => exact ⟨rep,.inl rfl,fun _ => rfl⟩
  | refuse => exact ⟨rep,.inl rfl,fun _ => rfl⟩
  | request next =>
    cases yes with
    | false => exact ⟨rep,.inl rfl,fun _ => rfl⟩
    | true =>
      obtain ⟨after,c⟩ := changed ordered size rep h fresh
      exact ⟨after,.inr c,fun bad => nomatch bad⟩

theorem concrete {t : Ty} {s : String} {f : Func}
    (recorded : record t s .VecTryReserve = some f)
    (length : xs.length = len.toNat) (ordered : len ≤ cap) (size : stride ≠ 0)
    (rep : Represents encode xs cap.toNat stride.toNat b)
    (o : Oracle) (k fresh : Nat) :
    let op := request xs cap n stride
    let r := WideReserve.reserve len cap n stride (o k)
    let c := grow b len cap n stride (o k) fresh
    Requires f op ∧ run o k op = some (reply xs r,k+r.attempts) ∧
    r.attempts = draws op ∧ Ensures f op (reply xs r) ∧
    Represents encode xs r.state stride.toNat c ∧
    (c = b ∨ Changed b c) ∧ (r.ok = false → c = b) := by
  obtain ⟨pre,eq,count,post⟩ := exactReply (n := n) recorded length ordered size o k
  exact ⟨pre,eq,count,post,preserve ordered size rep (o k) fresh⟩

end Makoto.S1.Heap.Reservation
