import LocalCDirectEnter

/-!
Read the result against the table as it was before the new input
allocations. No candidate, matching index or table image after the
read is supplied. Existing residents live outside both input grants.
-/
namespace NativeProof.LocalCEnter
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Files Policy matchesFiles)
open LocalCGuardLog (Difference)
open LocalCPrepare (Pair Row paired clock pair Run)
open LocalCEntry (x All External Available image address)
open LocalCBucketEnd (Data State finish flag owner)
open LocalCDecision (data)
open LocalCHash (bucket)
open LocalCLookup (Locals Result)
open LocalCTest (word)
open LocalCLookupIO (seq)

attribute [local irreducible] LocalCImages.scalar LocalCHash.selected data

def prior (m : Memory) (key : List Byte) := image m (bucket key).val

structure Position (m : Memory) (key : List Byte) (j : Nat) : Prop where
  bound : j ≤ (prior m key).len
  skipped : ∀ k, k < j → data m (address m (bucket key).val k) ≠ key
  found : j < (prior m key).len → data m (address m (bucket key).val j) = key

def decision (m : Memory) (key : List Byte) (insert j : Nat) : Data :=
  ⟨(bucket key).val,j,insert,(prior m key).len,(prior m key).cap⟩

structure Report (v : Visible) (t : Memory) (d : Data) : Prop where
  selected : word v t 16 8 = some d.slot
  chain : word v t 48 8 = some (owner 256 d.slot)
  pos : word v t 184 8 = some d.pos
  found : word v t 224 4 = some (flag d.hit)
  growth : word v t 228 4 = some (flag d.grows)
  capacity : word v t 232 8 = some d.nextCap

variable {v : Visible} {m u t s : Memory} {f g : Files} {delta : Difference}
  {key val : List Byte} {insert j : Nat} {q : LocalCImages.Code} {post : Memory → Prop}

theorem Position.unique {k : Nat} (a : Position m key j) (b : Position m key k) : j = k := by
  have left : ¬ j < k := fun lt => b.skipped j lt (a.found (Nat.lt_of_lt_of_le lt b.bound))
  have right : ¬ k < j := fun lt => a.skipped k lt (b.found (Nat.lt_of_lt_of_le lt a.bound))
  omega

theorem position (inputs : Pair v s u insert key val) (table : All v s) (old : External s)
    (done : Result u x j) (state : State v t (x.exit u) (finish (x.exit u) (x.result u insert j))) :
    Position s key j ∧ Report v t (decision s key insert j) := by
  have slot := inputs.input.slot
  have idx := (bucket key).isLt
  have info : x.info u = prior s key := by
    change image u (x.slot u) = _
    rw [slot]
    exact inputs.frame.header idx
  have priorKey (k : Nat) (hk : k < (prior s key).len) :
      LocalCSearch.equal u x.scan (x.info u).ptr k ↔
        data s (address s (bucket key).val k) = key := by
    have same := ((table _ idx).same idx old inputs.frame).2 k hk
    rw [inputs.frame.addr idx] at same
    rw [info]
    change data u (address s (bucket key).val k) = data u 24 ↔ _
    rw [same,inputs.left.value]
  have bound := done.bounds.2
  rw [info] at bound
  refine ⟨⟨bound,?_,?_⟩,?_⟩
  · intro k hk hit
    exact done.skipped k (Nat.zero_le _) hk ((priorKey k (Nat.lt_of_lt_of_le hk bound)).mpr hit)
  · intro lt
    exact (priorKey j lt).mp (done.found (by rw [info]; exact lt))
  let d := decision s key insert j
  have eq : x.result u insert j = d := by
    rw [Locals.result,slot,info]
    rfl
  rw [eq] at state
  have chain := state.get (.arg .owner) (x.ptr u) rfl
  change word v t 48 8 = some (owner 256 (x.slot u)) at chain
  rw [slot] at chain
  exact ⟨state.get (.arg .slot) d.slot rfl,chain,state.get (.arg .atIndex) j rfl,
    state.get (.arg .hit) (flag d.hit) rfl,state.get (.arg .grows) (flag d.grows) rfl,
    state.get (.arg .nextCap) d.nextCap rfl⟩

theorem afterTable {p : Policy} (o : Order) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (writes : Run v p q m s) (row : Row v s insert) (size : key.length ≤ 8)
    (limit : val.length ≤ 8) (skip : insert = 0 → val = [])
    (table : All v s) (old : External s) (available : Available s insert key)
    (result : ∀ j t, Position s key j → Report v t (decision s key insert j) → post t) :
    let code := seq q (pair v key val)
    Checked v p m f g (plain v code o) (observed v code o (clock key val) delta) post := by
  obtain ⟨u,read,inputs⟩ := paired p row size limit skip
  obtain ⟨entry,tail,_,room⟩ := inputs.admission table old available
  apply joined o io fresh different (writes.thenDo read) inputs entry tail room
  intro j t done state
  obtain ⟨pos,report⟩ := position inputs table old done state
  exact result j t pos report

run_cmd do
  checkNativeProofAxioms ``Position.unique
  checkNativeProofAxioms ``position
  checkNativeProofAxioms ``afterTable

end NativeProof.LocalCEnter
