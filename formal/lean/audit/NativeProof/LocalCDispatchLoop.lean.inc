import LocalCDispatchBytes

/-!
The generated mk_fn25 reads the length of the parameter once in
mk_fn38 and obtains each byte through mk_fn33 with the original index.
The copied parameter and loop locals are represented by values. Each
pointer dereference remains a program load. The bound excludes fuel
exhaustion, narrowing wraparound and the fallback subscript.
-/
namespace NativeProof.LocalCDispatch
open LocalCFrame (Memory Visible Byte)
open LocalCCandidate (Fields)
open LocalCPrepare (Run)
open LocalCTest (word)
open LocalCImages (Code)
open LocalCEvaluation (Policy Inserts)
open LocalCHash (key bucket load loadInserts)
open LocalLookup (hashLoop)

def mask (width : Nat) := (2^64 - 1 : Nat) >>> ((64 - width) &&& 63)
def narrow (x : Nat) := (x % 2^64) &&& mask 64

def step (h b : Nat) := narrow (narrow (h * 3) + narrow b) % 4

def index (i n : Nat) :=
  if i < n then i else i % (n + if n = 0 then 1 else 0)

def loop (v : Visible) (arg : Fields) (k : Nat → Code) : Nat → Nat → Nat → Code
  | 0, i, h => if i < arg.len then .stop else k h
  | fuel+1, i, h =>
    if i < arg.len then
      let next := narrow (i+1)
      load v (arg.ptr + index i arg.len) 1 fun b =>
        loop v arg k fuel next (step h b)
    else k h

variable {v : Visible} {m u : Memory} {p : Policy} {k : Nat → Code} {arg : Fields}
  {h i fuel n : Nat} {bs : List Byte}

theorem noWrap (small : n < 2^64) : narrow n = n := by
  change n % 2^64 &&& (2^64 - 1) = n
  rw [Nat.mod_eq_of_lt small,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt small]

theorem reduced (b : Byte) (small : h < 4) :
    step h b.val = (3*h + b.val) % 4 := by
  rw [step,noWrap (n := h*3) (by omega),noWrap (n := b.val) (by omega),
    noWrap (by omega),Nat.mul_comm h]

theorem loopInserts (added : ∀ y, Inserts v (k y) (k y)) :
    Inserts v (loop v arg k fuel i h) (loop v arg k fuel i h) := by
  induction fuel generalizing i h with
  | zero =>
    rw [loop]
    split
    · exact .stop
    · exact added _
  | succ fuel ih =>
    rw [loop]
    split
    · exact loadInserts fun _ => ih
    · exact added _

def Bytes (v : Visible) (m : Memory) (a i : Nat) (bs : List Byte) :=
  ∀ j (hj : j < bs.length), word v m (a + (i+j)) 1 = some bs[j].val

theorem Bytes.tail {b : Byte} {a : Nat} (got : Bytes v m a i (b::bs)) :
    Bytes v m a (i+1) bs := by
  intro j hj
  rw [Nat.add_assoc i 1 j,Nat.add_comm 1 j]
  exact got (j+1) (by simp [hj])

theorem progressed (small : h < 4) (size : arg.len = i + bs.length)
    (bound : arg.len ≤ 8) (room : bs.length ≤ fuel) (read : Bytes v m arg.ptr i bs)
    (added : ∀ y, Inserts v (k y) (k y))
    (next : Run v p (k (hashLoop h (key bs)).1) m u) :
    Run v p (loop v arg k fuel i h) m u := by
  induction bs generalizing h i fuel with
  | nil =>
    have stop : ¬ i < arg.len := by simp [size]
    cases fuel <;> rw [loop,if_neg stop] <;> exact next
  | cons b bs ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      have head : word v m (arg.ptr+i) 1 = some b.val := read 0 (by simp)
      have take : i < arg.len := by simp [size]
      rw [loop,if_pos take,index,if_pos take,noWrap (n := i+1) (by omega)]
      apply Run.read head (fun _ => loopInserts added)
      rw [reduced b small]
      apply ih (Nat.mod_lt _ (by decide)) (by simp only [size,List.length_cons]; omega)
        (by simpa using room) read.tail
      exact next

theorem hashed (size : arg.len = bs.length) (bound : bs.length ≤ 8)
    (read : Bytes v m arg.ptr 0 bs) (added : ∀ y, Inserts v (k y) (k y))
    (next : Run v p (k (bucket bs).val) m u) :
    Run v p (loop v arg k 8 0 0) m u := by
  rw [bucket,← LocalLookup.hashed] at next
  exact progressed (by decide) (by simpa using size) (by omega) bound read added next

run_cmd do
  checkNativeProofAxioms ``noWrap
  checkNativeProofAxioms ``reduced
  checkNativeProofAxioms ``loopInserts
  checkNativeProofAxioms ``Bytes.tail
  checkNativeProofAxioms ``progressed
  checkNativeProofAxioms ``hashed

end NativeProof.LocalCDispatch
