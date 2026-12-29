import FrameHeapCounts

/-! Control rows for the extracted Slot methods. The harness uses
    strong references only. It records whether the write took place
    at the same address without exporting pointer values. -/

namespace NativeProof.Frames.Storage.Memory
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Samples

def slots (n : Nat) : File := (List.replicate n (Slot.shared 0)).toArray

def roots (waiting saved : Nat) : Roots :=
  ⟨[⟨slots waiting,[],⟨0,none⟩⟩], List.replicate saved 0⟩

def word (v : Value) : Nat :=
  match v with
  | .words [x] => x
  | _ => 0

def sample (x localCount callerCount savedCount : Nat) : List Nat :=
  let r := roots callerCount savedCount
  let s := slots (localCount+1)
  let h : Heap := ⟨fun _ => .words [x],fun _ => .flag false⟩
  let before := owners r s 0
  let a := if before = 1 then 0 else 1
  let changed := if x = 0 then 1 else 0
  let h' := h.put a (.words [changed])
  let current := s.setIfInBounds 0 (.shared a)
  let previous := if a = 0 then 0 else owners r current 0
  [x,localCount,callerCount,savedCount,before,before-1,
    owners r current a,if a = 0 then 1 else 0,previous,
    word (h'.shared a),if previous = 0 then 0 else word (h'.shared 0)]

def rows : List (List Nat) :=
  [0,1,18446744073709551615].flatMap fun x =>
    (List.range 4).flatMap fun active =>
      (List.range 4).flatMap fun pending =>
        (List.range 4).map (sample x active pending)

theorem count : rows.length = 192 := by decide

theorem ownersAtStart (i j k : Nat) : owners (roots j k) (slots (i+1)) 0 = i+1+j+k := by
  simp [owners,roots,slots,waiting,activeAddresses,Slot.address]
  omega

theorem inPlace (i j k : Nat) :
    Free (roots j k) (slots (i+1)) 0 0 ↔ i = 0 ∧ j = 0 ∧ k = 0 := by
  have root : (slots (i+1))[0]? = some (Slot.shared 0) := by simp [slots]
  rw [sole root,ownersAtStart]
  omega

theorem choice (i j k : Nat) (h : Heap) (v : Value) :
    let r := roots j k
    let s := slots (i+1)
    let a := if owners r s 0 = 1 then 0 else 1
    Modify r s 0 h v (.shared 0) (h.put a v) (.shared a) := by
  have root : (slots (i+1))[0]? = some (Slot.shared 0) := by simp [slots]
  dsimp only
  apply (copyOnWrite root).mpr
  split
  · exact ⟨rfl,Or.inl ⟨rfl,by assumption⟩⟩
  refine ⟨rfl,Or.inr ⟨by decide,?_⟩⟩
  simp [owners,roots,slots,waiting,activeAddresses,Slot.address,List.count_eq_zero]

run_cmd do
  checkNativeProofAxioms ``count
  checkNativeProofAxioms ``ownersAtStart
  checkNativeProofAxioms ``inPlace
  checkNativeProofAxioms ``choice

end Samples

end NativeProof.Frames.Storage.Memory
