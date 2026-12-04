namespace Norito.Release.Utf8Progress
open Norito.Release.Utf8Scalar

inductive Ending where
  | native (retPC : Nat)
  | short (ret : Utf8Scalar.End)
  deriving DecidableEq

-- A run counts linked validator instructions. CMP/B.cond is the only
-- two-word control projection; a returning external BL costs one caller word.
inductive Run (tab : Nat → Option Row) (cost : Nat → Nat) (entry : Nat)
    (choices : Nat → Nat → Bool) (clobbers : Nat → BitVec 64) (bytes : Nat → Bool) :
    Nat → Nat → Nat → Ending → Prop
  | ret {pc n r} (atPC : tab pc = some r)
      (exit : eval r.op n (choices pc n) (clobbers pc) = .returned) :
      Run tab cost entry choices clobbers bytes pc n 1 (.native pc)
  | short {pc n r steps ret} (atPC : tab pc = some r)
      (handoff : eval r.op n (choices pc n) (clobbers pc) = .short)
      (tail : Utf8Scalar.Runs Utf8Scalar.code bytes (Utf8Scalar.pack entry n 0 0) steps ret) :
      Run tab cost entry choices clobbers bytes pc n steps (.short ret)
  | step {pc n r q m steps ret} (atPC : tab pc = some r)
      (next : eval r.op n (choices pc n) (clobbers pc) = .next q m)
      (rest : Run tab cost entry choices clobbers bytes q m steps ret) :
      Run tab cost entry choices clobbers bytes pc n (cost pc+steps) ret

theorem join {tab cost entry limit} (costBound : ∀ pc, cost pc ≤ 2)
    (scalar : ∀ n, 0<n → n<16 → ∀ select, ∃ steps ret,
      Utf8Scalar.Runs Utf8Scalar.code select (Utf8Scalar.pack entry n 0 0) steps ret ∧ steps ≤ limit)
    (choices clobbers bytes) {fuel pc n} (h : Reaches tab fuel pc n) :
    ∃ steps ret, Run tab cost entry choices clobbers bytes pc n steps ret ∧ steps ≤ 2*fuel+limit := by
  induction fuel generalizing pc n with
  | zero => contradiction
  | succ fuel ih =>
    obtain ⟨r,found,all⟩ := h
    have step := all (choices pc n) (clobbers pc)
    cases eq : eval r.op n (choices pc n) (clobbers pc) with
    | returned => exact ⟨1,_,.ret found eq,by omega⟩
    | short =>
      rw [eq] at step
      obtain ⟨dt,ret,run,max⟩ := scalar n step.1 step.2 bytes
      exact ⟨dt,_,.short found eq run,by omega⟩
    | next q m =>
      rw [eq] at step
      obtain ⟨dt,ret,run,max⟩ := ih step
      have small := costBound pc
      exact ⟨_,_,.step found eq run,by omega⟩

end Norito.Release.Utf8Progress
