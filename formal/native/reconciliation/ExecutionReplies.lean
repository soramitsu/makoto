import ExecutionWrites
/-! Results of the paired helper interpreters at reached decoder calls.
The floating-control projection keeps only the observed rounding bits.
No call argument can consume a failed assertion or undefined outcome. -/
namespace NiuePay.ExecutionReplies
open ExecutionWrites
set_option autoImplicit false

structure Bank where
  shifts : List (Nat × Nat)
  constraints : List (String × Nat)
  constants : List Nat
  rounding : List Nat
  vfp : List Nat

inductive Masks where
  | undefined
  | assertion
  | pair (write test : Nat)
  deriving DecidableEq

def masks (n s r : Nat) (immediate : Bool) (width : Nat) : Masks :=
  let k := Nat.log2 (64*n+63-s)
  let size := 2^k
  if k < 1 then .undefined
  else if width < size then .assertion
  else
    let count := s % size
    if immediate && count == size-1 then .undefined
    else
      let rotation := r % size
      let d := (count + size - rotation) % size
      let raw := 2^(count+1)-1
      let mask := 2^size-1
      let rotated := ((raw >>> rotation) ||| (raw <<< (size-rotation))) &&& mask
      let copies := (2^width-1) / mask
      .pair (rotated * copies) ((2^(d+1)-1) * copies)

def widthIndex : Int → Option Nat
  | 16 => some 0
  | 32 => some 1
  | 64 => some 2
  | _ => none

def constantIndex : String → Option Nat
  | "half" => some 0
  | "one" => some 1
  | "two" => some 2
  | _ => none

def answer (b : Bank) (fp : BitVec 64) (key : String) (args : List Int) : Option Nat := do
  match args with
  | [] =>
    if key == "fpcr" || key == "fpscr" then return fp.toNat
    else b.constraints.lookup key
  | [x] =>
    if key == "round_mode" then b.rounding[x.toNat / 2^22 % 4]?
    else if key == "rounding" then b.rounding[x.toNat]?
    else none
  | [x,y] =>
    if key == "first_shift_tuple" || key == "second_shift_tuple" then
      let pair ← b.shifts[32*x.toNat+y.toNat]?
      return if key == "first_shift_tuple" then pair.1 else pair.2
    else
      let w ← widthIndex y
      if key == "vfp_imm" then b.vfp[256*w+x.toNat]?
      else
        let k ← constantIndex key
        b.constants[6*k+3*x.toNat+w]?
  | [n,s,r,i,m] =>
    match masks n.toNat s.toNat r.toNat (test i) m.toNat with
    | .pair a d =>
      if key == "first_bitmasks" then some a
      else if key == "second_bitmasks" then some d
      else none
    | _ => none
  | _ => none

/-- The fallback only totalizes the expression interpreter. It can never
supply the value of a normally consumed helper response. -/
def frame (b : Bank) (word : Nat) (passed : Bool) (fp : BitVec 64) (unused : Nat) : Frame :=
  ⟨word,passed,fun k args => ↑((answer b fp k args).getD unused)⟩

theorem supplied (b : Bank) (word : Nat) (passed : Bool) (fp : BitVec 64) (unused : Nat)
    (k : String) (args : List Int) (n : Nat) (ok : answer b fp k args = some n) :
    (frame b word passed fp unused).reply k args = ↑n := by simp [frame,ok]

theorem independent_banks (a b : Bank) (same : b = a) (word : Nat) (passed : Bool)
    (fp : BitVec 64) (unused : Nat) (t : Trace) (reached : (!t.gated || passed) = true) :
    ∃ j v, j < t.events.length ∧
      observe (frame a word passed fp unused) false t = some (j,v) ∧
      observe (frame b word passed fp unused) true t = some (j,v) := by
  subst b
  obtain ⟨j,v,lt,h⟩ := terminal (frame a word passed fp unused) t reached
  exact ⟨j,v,lt,h false,h true⟩

theorem mask_undefined : masks 0 63 0 true 64 = .undefined := by decide
theorem mask_width : masks 1 0 0 false 32 = .assertion := by decide
theorem mask_ror : masks 0 3 31 true 64 = .pair 128849018910 133143986207 := by decide
theorem mask_all : masks 1 63 0 false 64 = .pair (2^64-1) (2^64-1) := by decide

#print axioms supplied
#print axioms independent_banks
#print axioms mask_undefined
#print axioms mask_width
#print axioms mask_ror
#print axioms mask_all
end NiuePay.ExecutionReplies
