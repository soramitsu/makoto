import LocalCPrepareEntry

/-!
All six arguments at lookup_end are initialized by the code. On an
empty table the insertion flag alone determines growth and capacity.
On a repeated key in a singleton bucket there is no growth.
-/
namespace NativeProof.LocalCPrepare
open LocalCFrame (Visible Memory Byte)
open LocalCTest (word)
open LocalCEntry (x)
open LocalCBucketEnd (Data State finish flag owner)
open LocalCLookup (Locals)
open LocalCHash (bucket)

attribute [local irreducible] LocalCImages.scalar LocalCHash.selected LocalCDecision.data

structure Answer (v : Visible) (t : Memory) (key : List Byte) (hit grows cap : Nat) : Prop where
  selected : word v t 16 8 = some (bucket key).val
  chain : word v t 48 8 = some (owner 256 (bucket key).val)
  pos : word v t 184 8 = some 0
  found : word v t 224 4 = some hit
  growth : word v t 228 4 = some grows
  capacity : word v t 232 8 = some cap

variable {v : Visible} {u t : Memory} {key : List Byte} {insert d : Nat}

theorem answer {n cap : Nat} (slot : x.slot u = (bucket key).val)
    (info : x.info u = ⟨d,n,cap⟩)
    (state : State v t (x.exit u) (finish (x.exit u) (x.result u insert 0))) :
    let a : Data := ⟨(bucket key).val,0,insert,n,cap⟩
    Answer v t key (flag a.hit) (flag a.grows) a.nextCap := by
  let a : Data := ⟨(bucket key).val,0,insert,n,cap⟩
  have eq : x.result u insert 0 = a := by rw [Locals.result,slot,info]
  rw [eq] at state
  have chain := state.get (.arg .owner) (x.ptr u) rfl
  change word v t 48 8 = some (owner 256 (x.slot u)) at chain
  rw [slot] at chain
  exact ⟨state.get (.arg .slot) a.slot rfl,chain,state.get (.arg .atIndex) 0 rfl,
    state.get (.arg .hit) (flag a.hit) rfl,state.get (.arg .grows) (flag a.grows) rfl,
    state.get (.arg .nextCap) a.nextCap rfl⟩

theorem emptyAnswer (slot : x.slot u = (bucket key).val)
    (info : x.info u = ⟨0,0,0⟩) (limit : insert ≤ 1)
    (state : State v t (x.exit u) (finish (x.exit u) (x.result u insert 0))) :
    Answer v t key 0 insert insert := by
  rcases (show insert = 0 ∨ insert = 1 by omega) with rfl | rfl <;>
    exact answer slot info state

theorem repeatedAnswer (slot : x.slot u = (bucket key).val)
    (info : x.info u = ⟨d,1,1⟩) (limit : insert ≤ 1)
    (state : State v t (x.exit u) (finish (x.exit u) (x.result u insert 0))) :
    Answer v t key 1 0 1 := by
  rcases (show insert = 0 ∨ insert = 1 by omega) with rfl | rfl <;>
    exact answer slot info state

run_cmd do
  checkNativeProofAxioms ``answer
  checkNativeProofAxioms ``emptyAnswer
  checkNativeProofAxioms ``repeatedAnswer

end NativeProof.LocalCPrepare
