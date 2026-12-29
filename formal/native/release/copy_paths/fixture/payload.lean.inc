import TextCopy
import Std.Tactic
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
def W : Nat := 2^64
def wadd (a b : Nat) : Nat := if a+b < W then a+b else a+b-W
def wsub (a b : Nat) : Nat := if b ≤ a then a-b else W+a-b
theorem copy_indices (out outLen atByte count i : Nat)
            (address : out+outLen < W) (within : atByte ≤ outLen)
            (fits : count ≤ outLen-atByte) (inside : i<count) :
            atByte+i < outLen ∧ atByte+i < W ∧ i+1 < W := by omega
theorem zero (out outLen atByte src srcLen n : Nat)
    (validOut : out + outLen < W) (validSrc : src + srcLen < W)
    (within : atByte ≤ outLen) (fits : n ≤ outLen-atByte) (reads : n ≤ srcLen)
    (disjoint : src+n ≤ out+atByte ∨ out+atByte+n ≤ src)
    (count : n = 0) :
  let v0 : Nat := wsub outLen atByte
  let v1 : Prop := 0 ≤ n
  let v2 : Prop := n = 0
  let v3 : Prop := if (¬ v2) then atByte ≤ outLen else False
  let v4 : Prop := if (¬ v2) then outLen = atByte else False
  let v5 : Prop := if v3 then v0 ≤ n else True
  let v6 : Prop := if v3 then n = v0 else False
  (¬ ((¬ v5 ∨ v6))) ∧ (n = 0) := by
  simp [count]
theorem zero_memory (m : Nat → UInt8) (out outLen atByte src srcLen n : Nat)
    (validOut : out + outLen < W) (validSrc : src + srcLen < W)
    (within : atByte ≤ outLen) (fits : n ≤ outLen-atByte) (reads : n ≤ srcLen)
    (disjoint : src+n ≤ out+atByte ∨ out+atByte+n ≤ src)
    (count : n = 0) :
  let v0 : Nat := wsub outLen atByte
  let v1 : Prop := 0 ≤ n
  let v2 : Prop := n = 0
  let v3 : Prop := if (¬ v2) then atByte ≤ outLen else False
  let v4 : Prop := if (¬ v2) then outLen = atByte else False
  let v5 : Prop := if v3 then v0 ≤ n else True
  let v6 : Prop := if v3 then n = v0 else False
  m = Makoto.NativeLoops.Suffix.copy m src (out+atByte) n := by
  subst n; rfl
theorem nonzero (out outLen atByte src srcLen n : Nat)
    (validOut : out + outLen < W) (validSrc : src + srcLen < W)
    (within : atByte ≤ outLen) (fits : n ≤ outLen-atByte) (reads : n ≤ srcLen)
    (disjoint : src+n ≤ out+atByte ∨ out+atByte+n ≤ src)
    (count : 0 < n) :
  let v0 : Nat := wsub outLen atByte
  let v1 : Prop := 0 ≤ n
  let v2 : Prop := n = 0
  let v3 : Prop := if (¬ v2) then atByte ≤ outLen else False
  let v4 : Prop := if (¬ v2) then outLen = atByte else False
  let v5 : Prop := if v3 then v0 ≤ n else True
  let v6 : Prop := if v3 then n = v0 else False
  let v7 : Nat := wadd out atByte
  let v8 : Prop := src ≤ v7
  let v9 : Prop := v7 = src
  let v10 : Nat := wsub src v7
  let v11 : Prop := src ≤ v7
  let v12 : Prop := v7 = src
  let v13 : Nat := wsub v7 src
  let v14 : Nat := if (v11 ∧ ¬ v12) then v13 else v10
  let v15 : Prop := n ≤ v14
  let v16 : Prop := v14 = n
  ((¬ v5 ∨ v6)) ∧ (¬ (v9)) ∧ (v15) ∧ v7 = out+atByte ∧ src = src ∧ n = n := by
  dsimp [wadd,wsub,W] at *
  repeat' first | omega | split
theorem nonzero_memory (m : Nat → UInt8) (out outLen atByte src srcLen n : Nat)
    (validOut : out + outLen < W) (validSrc : src + srcLen < W)
    (within : atByte ≤ outLen) (fits : n ≤ outLen-atByte) (reads : n ≤ srcLen)
    (disjoint : src+n ≤ out+atByte ∨ out+atByte+n ≤ src)
    (count : 0 < n) :
  let v0 : Nat := wsub outLen atByte
  let v1 : Prop := 0 ≤ n
  let v2 : Prop := n = 0
  let v3 : Prop := if (¬ v2) then atByte ≤ outLen else False
  let v4 : Prop := if (¬ v2) then outLen = atByte else False
  let v5 : Prop := if v3 then v0 ≤ n else True
  let v6 : Prop := if v3 then n = v0 else False
  let v7 : Nat := wadd out atByte
  let v8 : Prop := src ≤ v7
  let v9 : Prop := v7 = src
  let v10 : Nat := wsub src v7
  let v11 : Prop := src ≤ v7
  let v12 : Prop := v7 = src
  let v13 : Nat := wsub v7 src
  let v14 : Nat := if (v11 ∧ ¬ v12) then v13 else v10
  let v15 : Prop := n ≤ v14
  let v16 : Prop := v14 = n
  Makoto.NativeLoops.Suffix.move m src v7 n = Makoto.NativeLoops.Suffix.copy m src (out+atByte) n := by
  have safe : out+atByte < W := by omega
  dsimp [wadd, wsub]; rw [if_pos safe]
  exact (Norito.Native.TextCopy.scalar_eq_memcpy m src (out+atByte) n disjoint).symm
