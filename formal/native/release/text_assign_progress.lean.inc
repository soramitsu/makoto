open Norito.Native.Flow Norito.Release.Bounds Norito.Release.Utf8Progress

-- These five predicates are produced by LSR/CBZ, CBZ W0, CBZ X20,
-- CMP/B.EQ and the unsigned SUB/SUBS/CSEL/CMP/B.HS dispatch.
def route (s d n : Nat) (valid : Bool) : List Bool :=
  [decide (n / 65536 = 0), !valid, decide (n = 0), decide (d = s),
   decide (n ≤ if s < d then (d+2^64-s)%2^64 else (s+2^64-d)%2^64)]

def branch (pc : Nat) : Option Nat :=
  [0x20,0x4c,0x50,0x5c,0x70].idxOf? (pc-start)

structure Trace where
  steps : Nat
  validator : Bool
  copy : Bool
  deriving DecidableEq, Repr

def walk (code : Array Nat) (paths : List Bool) : Nat → Nat → Option Trace
  | 0, _ => none
  | rest+1, pc => do
    guard (start ≤ pc && (pc-start)%4 == 0)
    let w ← code[(pc-start)/4]?
    let transfer ← decode env false start (start+4*code.size) pc w
    match transfer with
    | .ret => return ⟨1,false,false⟩
    | .go q =>
      let t ← walk code paths rest q
      -- The only returning import on a valid trace is memcpy.
      if w >>> 26 == 37 then
        guard (target pc (w%2^26) 26 == some memcpyPC && !t.copy)
        return {t with steps := t.steps+1, copy := true}
      return {t with steps := t.steps+1}
    | .choose a b =>
      let i ← branch pc
      let taken ← paths[i]?
      let t ← walk code paths rest (if taken then b else a)
      return {t with steps := t.steps+1}
    | .call q next =>
      guard (q == validatorPC && pc == start+0x48)
      let t ← walk code paths rest next
      guard (!t.validator)
      return {t with steps := t.steps+1, validator := true}
    | .abort => none

theorem shortPaths (valid empty equal far : Bool) :
    walk raw [false,valid,empty,equal,far] 87 start = some ⟨14,false,false⟩ ∧
    walk raw [true,true,empty,equal,far] 87 start = some ⟨19,true,false⟩ ∧
    walk raw [true,false,true,equal,far] 87 start = some ⟨23,true,false⟩ := by
  cases valid <;> cases empty <;> cases equal <;> cases far <;> decide +kernel

theorem copied : walk raw [true,false,false,false,true] 87 start = some ⟨35,true,true⟩ := by decide +kernel

-- A disjoint one-byte input reaches the changed B.HS. Its target is itself.
theorem copyBranchMutation :
    walk (raw.set! (0x70/4) 0x54000002) (route 512 4096 1 true) 87 start = none ∧
    target (start+0x70) 0 19 = some (start+0x70) := by decide +kernel

def Validator (choose : Nat → Nat → Bool) (clobber : Nat → BitVec 64) (bytes : Nat → Bool)
    (n dt : Nat) : Prop :=
  ∃ pc ret, entry 0 n n = some pc ∧
    Run decodedTable nativeCost 84 choose clobber bytes pc (entryCount 0 n n) dt ret

theorem finishes (s d n : Nat) (valid : Bool)
    (hs : s < 2^64) (hd : d < 2^64) (hn : n < 2^64)
    (disjoint : s+n ≤ d ∨ d+65544 ≤ s)
    (choose : Nat → Nat → Bool) (clobber : Nat → BitVec 64) (bytes : Nat → Bool) :
    ∃ t dt, walk raw (route s d n valid) 87 start = some t ∧
      (if t.validator then Validator choose clobber bytes n dt else dt = 0) ∧
      t.steps + (if t.validator then 19+dt else 0) ≤ 88*(min n 65535)+439 ∧
      t.copy = (decide (0 < n ∧ n ≤ 65535) && valid) := by
  by_cases size : n < 65536
  · have div : decide (n/65536 = 0) = true := by apply decide_eq_true; omega
    obtain ⟨pc, dt, result, began, returned, cost⟩ :=
      validatorTerminates 0 n n ⟨by decide, hn, hn⟩ choose clobber bytes
    have child : Validator choose clobber bytes n dt := ⟨pc,result,began,returned⟩
    have width : min n 65535 = n := by omega
    have cpu : dt+19 ≤ 88*n+404 := by omega
    cases valid with
    | false =>
      exact ⟨⟨19,true,false⟩,dt,by simp only [route, div, Bool.not_false]; apply (shortPaths false _ _ _).2.1,
             child, by change 19+(19+dt) ≤ _; omega, by simp⟩
    | true =>
      by_cases empty : n = 0
      · subst n
        exact ⟨⟨23,true,false⟩,dt,by simp only [route, Bool.not_true, decide_true]; apply (shortPaths false false _ _).2.2,
               child, by change 23+(19+dt) ≤ _; omega, by decide⟩
      · have separate : s+n ≤ d ∨ d+n ≤ s := by omega
        have apart : d ≠ s := by omega
        have distance : n ≤ (if s < d then (d+2^64-s)%2^64 else (s+2^64-d)%2^64) := by
          split <;> omega
        exact ⟨⟨35,true,true⟩,dt,by simpa only [route,div,Bool.not_true,decide_eq_false empty,decide_eq_false apart,
                                     decide_eq_true distance] using copied,
               child, by change 35+(19+dt) ≤ _; omega, by simp [show 0 < n ∧ n ≤ 65535 by omega]⟩
  · have div : decide (n/65536 = 0) = false := by apply decide_eq_false; omega
    exact ⟨⟨14,false,false⟩,0,by simp only [route,div]; apply (shortPaths _ _ _ _).1,
           rfl, by change 14+0 ≤ _; omega, by simp [show ¬ (0 < n ∧ n ≤ 65535) by omega]⟩
