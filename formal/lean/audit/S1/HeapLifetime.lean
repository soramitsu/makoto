import HeapStorage

/-! Arbitrary reservation histories for one vector, without replenishing
the allocator oracle after failures. A successful replacement retires
its old generation permanently. Release ends all permissions. -/
namespace Makoto.S1.Heap.Reservation
open NativeProof
open NativeProof.ByteReserve (Word)
open Contracts Schema

structure Live where
  cap : Word
  storage : Storage
  cursor : Nat

structure Request where
  count : Word
  address : Nat

structure Valid {α : Type} (encode : α → List UInt8) (xs : List α) (len stride : Word)
    (x : Live) : Prop where
  length : xs.length = len.toNat
  ordered : len ≤ x.cap
  positive : stride ≠ 0
  rep : Represents encode xs x.cap.toNat stride.toNat x.storage

def outcome (len stride : Word) (o : Oracle) (x : Live) (q : Request) :=
  WideReserve.reserve len x.cap q.count stride (o x.cursor)

def perform (len stride : Word) (o : Oracle) (x : Live) (q : Request) : Live :=
  let r := outcome len stride o x q
  ⟨BitVec.ofNat 64 r.state,
    grow x.storage len x.cap q.count stride (o x.cursor) q.address,x.cursor+r.attempts⟩

def sequence (len stride : Word) (o : Oracle) :=
  fun (x : Live) (qs : List Request) => qs.foldl (perform len stride o) x

variable {α : Type} {xs : List α} {len stride : Word} {x : Live}
    {encode : α → List UInt8} {t : Ty} {s : String} {f : Func}

theorem header (valid : Valid encode xs len stride x) (q : Request) (o : Oracle) :
    let r := outcome len stride o x q
    let y := perform len stride o x q
    y.cap.toNat = r.state ∧ len ≤ y.cap := by
  have size : 0 < stride.toNat :=
    Nat.pos_of_ne_zero fun z => valid.positive (BitVec.eq_of_toNat_eq z)
  have limit : x.cap.toNat ≤ WideReserve.slots stride.toNat := by
    apply (Nat.le_div_iff_mul_le size).mpr
    rw [← valid.rep.reserved]
    exact valid.rep.valid.2.1
  obtain ⟨le,success,failure⟩ :=
    WideReserve.capacity (n := q.count) valid.ordered valid.positive limit (o x.cursor)
  have small : WideReserve.slots stride.toNat ≤ 2^62 := Nat.div_le_self _ _
  have top := Nat.lt_of_le_of_lt le (Nat.lt_of_le_of_lt small (show 2^62 < 2^64 by decide))
  simp only [perform,outcome,BitVec.le_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt top,true_and]
  cases h : (WideReserve.reserve len x.cap q.count stride (o x.cursor)).ok with
  | true => exact Nat.le_trans (Nat.le_add_right _ _) (success h)
  | false => rw [failure h]; exact BitVec.le_def.mp valid.ordered

theorem next (valid : Valid encode xs len stride x) (q : Request) (o : Oracle) :
    let y := perform len stride o x q
    Valid encode xs len stride y ∧ x.storage.generation ≤ y.storage.generation := by
  obtain ⟨eq,ordered⟩ := header valid q o
  obtain ⟨rep,h,_⟩ := preserve (n := q.count) valid.ordered valid.positive
    valid.rep (o x.cursor) q.address
  refine ⟨⟨valid.length,ordered,valid.positive,?_⟩,?_⟩
  · rw [eq]; exact rep
  rcases h with same | changed
  · simp only [perform,same,Nat.le_refl]
  · simp only [perform,changed.epoch,Nat.le_succ]

def Conforms (f : Func) (xs : List α) (len stride : Word) (o : Oracle) (x : Live)
    (q : Request) :=
  let op := request xs x.cap q.count stride
  let r := outcome len stride o x q
  let y := perform len stride o x q
  Requires f op ∧ run o x.cursor op = some (reply xs r,y.cursor) ∧
  y.cursor = x.cursor + draws op ∧ Ensures f op (reply xs r) ∧
  y.cap.toNat = r.state ∧ (y.storage = x.storage ∨ Changed x.storage y.storage) ∧
  (r.ok = false → y.storage = x.storage ∧ y.cap = x.cap)

theorem conforms (recorded : record t s .VecTryReserve = some f)
    (valid : Valid encode xs len stride x) (q : Request) (o : Oracle) :
    Conforms f xs len stride o x q := by
  obtain ⟨req,eq,count,post,_,status,no⟩ := concrete (n := q.count)
    recorded valid.length valid.ordered valid.positive valid.rep o x.cursor q.address
  have same := (header valid q o).1
  refine ⟨req,eq,congrArg (x.cursor+·) count,post,same,status,?_⟩
  intro bad
  refine ⟨no bad, BitVec.eq_of_toNat_eq (same.trans ?_)⟩
  have p := (ensures_iff recorded (formed valid.length valid.ordered)).mp post
  obtain ⟨_,a,b,h,_,_,noGrowth⟩ := p
  obtain ⟨rfl,hb⟩ := Reply.reserved.inj h
  subst b
  exact noGrowth bad

theorem history (valid : Valid encode xs len stride x) (o : Oracle) (qs : List Request) :
    let y := sequence len stride o x qs
    Valid encode xs len stride y ∧ x.storage.generation ≤ y.storage.generation := by
  induction qs generalizing x with
  | nil => exact ⟨valid,Nat.le_refl _⟩
  | cons q qs ih =>
    obtain ⟨ok,le⟩ := next valid q o
    obtain ⟨v,h⟩ := ih ok
    exact ⟨v,Nat.le_trans le h⟩

theorem atPosition (recorded : record t s .VecTryReserve = some f)
    (valid : Valid encode xs len stride x) (o : Oracle) (qs : List Request) (q : Request) :
    Conforms f xs len stride o (sequence len stride o x qs) q :=
  conforms recorded (history valid o qs).1 q o

theorem permanent (valid : Valid encode xs len stride x) (o : Oracle) (q : Request)
    (grew : Changed x.storage (perform len stride o x q).storage)
    (qs : List Request) (i : Nat) :
    ¬ permits (sequence len stride o x (q::qs)).storage x.storage.generation i := by
  intro stalePtr
  have ineq := (history (next valid q o).1 o qs).2
  rw [grew.epoch] at ineq
  exact Nat.ne_of_lt ineq stalePtr.1

theorem released (x : Live) (len stride : Word) (o : Oracle) (qs : List Request) (g i : Nat) :
    ¬ permits (release (sequence len stride o x qs).storage) g i := dead _ _ _

end Makoto.S1.Heap.Reservation
