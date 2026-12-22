import LoanCounterLoop

/-! Progress and exact slot behavior for one iteration and one exit of
the byte counter, using the mixed call plans from the merged Core. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Loop
open Fixture (Row)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

variable {s : Frame} {n i : Nat} {x y u v : Row} {order : Sequence.Orders}

theorem invoke (live : Live s (n+1) i (rows x y u v)) (bound : n < 255)
    (ok : Sequence.Allowed order) :
    suspendedStep merged order s =
      some (setSlot (bindArray s (written x y u v)) 5 (some (.num .u8 n))) := by
  have h := physical linked s x y u v (j := ((n+1 : Nat) : Int)) (by omega) ok
  dsimp only at h
  rw [saved live] at h
  simpa using h

theorem finish (live : Live s 0 i (rows x y u v)) (ok : Sequence.Allowed order) :
    block merged order code.tail s = some (bindArray s (written x y u v)) := by
  have h := physical_exit linked s x y u v ok
  have hs : bindArray s (rows x y u v) = s := by
    funext j
    by_cases e : j = 1
    · subst j; exact live.1.symm
    · exact slot_frame _ _ e
  dsimp only at h
  rw [hs] at h
  simp [block,code,List.foldlM,applyOp,h]

def advanced (s : Frame) (n i : Nat) (a : Value) : Frame :=
  let t := setSlot (bindArray s a) 5 (some (.num .u8 n))
  let v := setSlot (setSlot t 2 (some (.num .u8 n))) 6 (some (.num .u16 i))
  setSlot v 3 (some (.num .u16 i))

theorem iterate (live : Live s (n+1) i (rows x y u v)) (bound : n+1+i ≤ 255)
    (ok : Sequence.Allowed order) :
    block merged order code.body s = some (advanced s n (i+1) (written x y u v)) := by
  have h := invoke live (by omega) ok
  have fit : 0 ≤ (i : Int) ∧ (i : Int) < 65535 := by omega
  simp [block,code,List.foldlM,applyOp,h,advanced,bindArray,setSlot,live.2.2,fit,Value.num,guard]

theorem stable (s : Frame) (n i : Nat) (a : Value) :
    let t := advanced s n i a
    Live t n i a ∧ t 0 = s 0 ∧ t 4 = s 4 ∧ t 5 = t 2 ∧ t 6 = t 3 :=
  ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem repeat_writes (x y u v : Row) :
    written x y (Dispatch.postLeft y u) (Dispatch.postRight y v) = written x y u v := rfl

#print axioms invoke
#print axioms finish
#print axioms iterate
#print axioms stable
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Loop
