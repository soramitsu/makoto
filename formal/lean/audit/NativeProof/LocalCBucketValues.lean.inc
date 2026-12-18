import LocalCBucketSlots
import LocalCBucketCheck

/-!
The integer expressions following the candidate loop. The conditional
operator evaluates only its selected branch. When growing a nonempty
bucket, c and c->cap are read twice. The multiplication is unsigned
size_t arithmetic even for a capacity outside the table invariant.
-/
namespace NativeProof.LocalCBucketEnd
open LocalCFrame (Visible Memory)
open LocalCTest (word Test Scalar Permutation Read Twin generate generate_insert scalar
  scalar_kept val_generate val_scalar operand result)
open LocalCBucket (image)

structure Data where
  slot : Nat
  pos : Nat
  insert : Nat
  len : Nat
  cap : Nat

def flag (ok : Bool) := if ok then 1 else 0

def Data.hit (d : Data) := decide (d.pos < d.len)
def Data.grows (d : Data) := d.insert != 0 && !d.hit && d.len == d.cap
def Data.nextCap (d : Data) :=
  if d.grows then if d.cap = 0 then 1 else 2*d.cap % 2^64 else d.cap

def start (s : Slots) (d : Data) : Known
  | .arg .slot => some d.slot
  | .arg .owner => some s.ptr
  | .arg .atIndex => some d.pos
  | .insert => some d.insert
  | .len => some d.len
  | .cap => some d.cap
  | _ => none

def withHit (s : Slots) (d : Data) := set (start s d) (.arg .hit) (flag d.hit)
def withGrows (s : Slots) (d : Data) := set (withHit s d) (.arg .grows) (flag d.grows)
def finish (s : Slots) (d : Data) := set (withGrows s d) (.arg .nextCap) d.nextCap

def growTest (s : Slots) : Test :=
  .both (.both (.truth (.load s.insert 8)) (.neg (.truth (.load (s.loc .hit) 4))))
    (.eq (.field (s.loc .owner) 8 8) (.field (s.loc .owner) 16 8))

def growth (o : Permutation) (s : Slots) := generate (fun _ => o) (growTest s)

def capacity (s : Slots) : Read Nat :=
  let cap := scalar .program (.field (s.loc .owner) 16 8)
  (scalar .program (.load (s.loc .grows) 4)).seq fun grows =>
    if grows = 0 then cap
    else cap.seq fun n =>
      if n = 0 then .done 1 else cap.seq fun k => .done (2*k % 2^64)

variable {m : Memory} {v : Visible} {s : Slots} {d : Data}

theorem growthTwin (o : Permutation) : Twin v (growth o s) (growth o s) :=
  generate_insert (fun _ => o) (growTest s)

theorem capacityTwin : Twin v (capacity s) (capacity s) := by
  have cap := scalar_kept (v := v) (.field (s.loc .owner) 16 8)
  apply Twin.same (scalar_kept (.load (s.loc .grows) 4))
  intro grows
  split
  · exact cap
  · apply Twin.same cap
    intro n
    split
    · exact Twin.ret rfl
    · exact cap.same fun _ => Twin.ret rfl

theorem hitValue (o : Permutation) (st : State v m s (start s d)) :
    (LocalCBucket.guard o (s.loc .atIndex) (s.loc .owner)).val v m = some d.hit := by
  let test := Test.lt (.load (s.loc .atIndex) 8) (.field (s.loc .owner) 8 8)
  change (generate (fun _ => o) test).val v m = _
  have pos : word v m (s.loc .atIndex) 8 = some d.pos := st.get (.arg .atIndex) _ rfl
  have cur : word v m (s.loc .owner) 8 = some s.ptr := st.get (.arg .owner) _ rfl
  have len : word v m (s.ptr+8) 8 = some d.len := st.get .len _ rfl
  simp only [val_generate, test, result, operand, pos, cur, len, Option.bind_some]
  rfl

theorem growthValue (o : Permutation) (st : State v m s (withHit s d)) :
    (growth o s).val v m = some d.grows := by
  have ins : word v m s.insert 8 = some d.insert := st.get .insert _ rfl
  have hit : word v m (s.loc .hit) 4 = some (flag d.hit) := st.get (.arg .hit) _ rfl
  have cur : word v m (s.loc .owner) 8 = some s.ptr := st.get (.arg .owner) _ rfl
  have len : word v m (s.ptr+8) 8 = some d.len := st.get .len _ rfl
  have cap : word v m (s.ptr+16) 8 = some d.cap := st.get .cap _ rfl
  simp only [growth, val_generate, growTest, result, operand, ins, hit, cur, len, cap,
    Option.bind_some, Data.grows]
  cases h : d.hit <;> by_cases insert : d.insert = 0 <;> simp [flag,insert]

theorem capacityValue (st : State v m s (withGrows s d)) :
    (capacity s).val v m = some d.nextCap := by
  have grow : word v m (s.loc .grows) 4 = some (flag d.grows) := st.get (.arg .grows) _ rfl
  have cur : word v m (s.loc .owner) 8 = some s.ptr := st.get (.arg .owner) _ rfl
  have cap : word v m (s.ptr+16) 8 = some d.cap := st.get .cap _ rfl
  simp only [capacity, Read.val_seq, val_scalar, operand, grow, Option.bind_some,
    Data.nextCap]
  cases h : d.grows <;> by_cases zero : d.cap = 0 <;>
    simp [flag,zero,Read.val_seq,val_scalar,operand,cur,cap,Read.val]

theorem accepted (limit : d.cap ≤ 8) :
    d.nextCap ≤ 8 ↔ (d.grows = true → d.cap ≤ 4) := by
  have noWrap : 2*d.cap % 2^64 = 2*d.cap := Nat.mod_eq_of_lt (by omega)
  rw [Data.nextCap, noWrap]
  split <;> rename_i test
  · simp only [test, true_implies]
    split <;> omega
  · simp [test,limit]

theorem flagFits (ok : Bool) : flag ok ≤ 1 := by cases ok <;> decide

theorem readyInputs {base : Nat} (owners : Owners base) (index : d.slot < 4)
    (selected : s.ptr = owner base d.slot) (st : State v m s (finish s d)) :
    Inputs m base s.loc := by
  have get (i : Arg) (x : Nat) (known : finish s d (.arg i) = some x) :
      LocalCMove.Readable m (s.loc i) (width i) ∧ image m (args s.loc) i = x :=
    initializedWord (st.get (.arg i) x known)
  have slot := (get .slot d.slot rfl).2
  have ptr := (get .owner s.ptr rfl).2
  refine ⟨owners,?_,by rw [slot]; exact index,by rw [slot, ptr, selected],?_,?_,?_⟩
  · intro i
    cases i <;> exact (get _ _ rfl).1
  · rw [(get .hit (flag d.hit) rfl).2]
    exact flagFits _
  · rw [(get .grows (flag d.grows) rfl).2]
    exact flagFits _
  · rw [slot, ←selected]
    intro i hi
    by_cases lo : i < 8
    · exact (initializedWord (st.get .len d.len rfl)).1 i lo
    · rw [show s.ptr+8+i = s.ptr+16+(i-8) by omega]
      exact (initializedWord (st.get .cap d.cap rfl)).1 (i-8) (by change i-8 < 8; omega)

theorem capacityControls :
    (Data.mk 0 0 1 0 0).nextCap = 1 ∧
    (Data.mk 0 4 1 4 4).nextCap = 8 ∧
    (Data.mk 0 8 1 8 8).nextCap = 16 ∧
    (Data.mk 0 7 1 8 8).nextCap = 8 ∧
    (Data.mk 0 8 0 8 8).nextCap = 8 := by decide

run_cmd do
  checkNativeProofAxioms ``growthTwin
  checkNativeProofAxioms ``capacityTwin
  checkNativeProofAxioms ``hitValue
  checkNativeProofAxioms ``growthValue
  checkNativeProofAxioms ``capacityValue
  checkNativeProofAxioms ``accepted
  checkNativeProofAxioms ``flagFits
  checkNativeProofAxioms ``readyInputs
  checkNativeProofAxioms ``capacityControls

end NativeProof.LocalCBucketEnd
