import audit.NativeProof.Limbs

/-! Independent fuel-bounded evaluator for the validated Core fragment used
by kernel.mkt. A missing binding, fault, unsupported value or exhausted fuel
cannot produce a successful Boolean. usize and u64 here are 64-bit. -/
namespace NativeProof.CoreExec
inductive Val where
  | unset
  | word (n : Nat)
  | flag (b : Bool)
  | words (xs : List Nat)
  deriving DecidableEq, Repr
abbrev Frame := Array Val

inductive Operand where
  | copy (localId : Nat)
  | const (v : Val)

structure Place where
  var : Nat
  index : Option Nat

inductive Bin where
  | add | sub | mul | div | shr | mask | eq | ne | lt | le | gt

inductive Expr where
  | use (x : Operand)
  | binary (op : Bin) (a b : Operand)
  | neg (a : Operand)
  | load (p : Place)
  | len (p : Place)
  | array (xs : List Operand)
  | repeat (x : Operand) (n : Nat)

inductive Arg where
  | value (x : Operand)
  | shared (var : Nat)
  | mutable (var : Nat)

inductive Stmt where
  | letv (dst : Nat) (v : Expr)
  | assign (p : Place) (x : Operand)
  | bounds (dst : Nat) (i : Operand) (p : Place)
  | branch (test : Operand) (yes no : List Stmt)
  | loop (head : List Stmt) (test : Operand) (body : List Stmt)
  | call (dst callee : Nat) (args : List Arg)
  | ret (x : Operand)

structure Fn where
  count : Nat
  body : List Stmt

private def takeWord : Val → Option Nat | .word n => some n | _ => none
private def takeArray : Val → Option (List Nat) | .words a => some a | _ => none
private def takeFlag : Val → Option Bool | .flag b => some b | _ => none

def operand (fr : Frame) : Operand → Option Val
  | .const v => some v
  | .copy i => do
    let v ← fr[i]?
    guard (v ≠ .unset)
    return v

def readPlace (fr : Frame) (p : Place) : Option Val := do
  let base ← operand fr (.copy p.var)
  match p.index with
  | none => return base
  | some idx =>
    let a ← takeArray base
    let i ← takeWord (← operand fr (.copy idx))
    return .word (← a[i]?)

def setLocal (fr : Frame) (i : Nat) (v : Val) : Option Frame := do
  guard (i < fr.size)
  return fr.setIfInBounds i v

def writePlace (fr : Frame) (p : Place) (v : Val) : Option Frame := do
  match p.index with
  | none => setLocal fr p.var v
  | some idx =>
    let a ← takeArray (← operand fr (.copy p.var))
    let i ← takeWord (← operand fr (.copy idx))
    guard (i < a.length)
    setLocal fr p.var (.words (a.set i (← takeWord v)))

private def word (n : Nat) : Option Val := do
  guard (n < 2^64)
  return .word n

def binary (op : Bin) (a b : Val) : Option Val := do
  match op with
  | .eq => return .flag (a == b)
  | .ne => return .flag (a != b)
  | _ =>
    let x ← takeWord a
    let y ← takeWord b
    match op with
    | .add => word (x + y)
    | .sub => guard (y ≤ x); word (x-y)
    | .mul => word (x*y)
    | .div => guard (y ≠ 0); word (x/y)
    | .shr => guard (y < 64); word (x >>> y)
    | .mask => word (x &&& y)
    | .lt => return .flag (x < y)
    | .le => return .flag (x ≤ y)
    | .gt => return .flag (x > y)
    | _ => none

def expr (fr : Frame) : Expr → Option Val
  | .use x => operand fr x
  | .binary op a b => do binary op (← operand fr a) (← operand fr b)
  | .neg a => do return .flag (!(← takeFlag (← operand fr a)))
  | .load p => readPlace fr p
  | .len p => do word (← takeArray (← readPlace fr p)).length
  | .array xs => do return .words (← xs.mapM (fun x => do takeWord (← operand fr x)))
  | .repeat x n => do return .words (List.replicate n (← takeWord (← operand fr x)))

def arg (fr : Frame) : Arg → Option Val
  | .value x => operand fr x
  | .mutable i | .shared i => operand fr (.copy i)

def bind (f : Fn) (values : List Val) : Option Frame := do
  guard (values.length ≤ f.count)
  return (values ++ List.replicate (f.count-values.length) Val.unset).toArray

def restore (fr callee : Frame) (args : List Arg) : Option Frame :=
  args.zipIdx.foldlM (fun prev (a,i) => do
    match a with
    | .mutable k => setLocal prev k (← callee[i]?)
    | _ => return prev) fr

def run (program : Nat → Option Fn) : Nat → Frame → List Stmt → Option (Val × Frame)
  | 0, _, _ => none
  | _+1, _, [] => none
  | fuel+1, fr, stmt :: tail => do
    match stmt with
    | .letv dst e => run program fuel (← setLocal fr dst (← expr fr e)) tail
    | .assign p x => run program fuel (← writePlace fr p (← operand fr x)) tail
    | .bounds dst idx p =>
      let i ← takeWord (← operand fr idx)
      guard (i < (← takeArray (← readPlace fr p)).length)
      run program fuel (← setLocal fr dst (.word i)) tail
    | .branch cond yes no =>
      let enabled ← takeFlag (← operand fr cond)
      run program fuel fr ((if enabled then yes else no) ++ tail)
    | .loop head cond body =>
      run program fuel fr (head ++ (.branch cond (body ++ [stmt]) [] :: tail))
    | .call dst id args =>
      let f ← program id
      let inputs ← args.mapM (arg fr)
      let (v, returned) ← run program fuel (← bind f inputs) f.body
      let caller ← restore fr returned args
      run program fuel (← setLocal caller dst v) tail
    | .ret x => return (← operand fr x, fr)

def observe (program : Nat → Option Fn) (fuel id : Nat) (args : List Val)
    (mutableArg : Option Nat) : Option (Val × Option Val) := do
  let f ← program id
  let (v, returned) ← run program fuel (← bind f args) f.body
  let output ← mutableArg.mapM (fun i => returned[i]?)
  return (v, output)

/-- Running a terminating program with additional evaluation fuel preserves
the full returned frame, including mutations performed by nested calls. -/
theorem extend_one (p : Nat → Option Fn) (fuel : Nat) (fr : Frame) (body : List Stmt) (out : Val × Frame)
    (ok : run p fuel fr body = some out) : run p (fuel+1) fr body = some out := by
  induction fuel generalizing fr body out with
  | zero => simp [run] at ok
  | succ n ih =>
    cases body with
    | nil => simp [run] at ok
    | cons s tail =>
      cases s with
      | letv dst e =>
        cases he : expr fr e <;> simp [run,he] at ok ⊢
        rename_i v
        cases hs : setLocal fr dst v <;> simp [hs] at ok ⊢
        exact ih _ _ _ ok
      | assign dst x =>
        cases h : operand fr x <;> simp [run,h] at ok ⊢
        rename_i v
        cases hw : writePlace fr dst v <;> simp [hw] at ok ⊢
        exact ih _ _ _ ok
      | bounds dst idx pl =>
        cases hi : operand fr idx <;> simp [run,hi] at ok ⊢
        rename_i v
        cases hw : takeWord v <;> simp [hw] at ok ⊢
        rename_i i
        cases hp : readPlace fr pl <;> simp [hp] at ok ⊢
        rename_i v
        cases ha : takeArray v <;> simp [ha] at ok ⊢
        rename_i arr
        by_cases bound : i < arr.length
        · simp [guard,bound] at ok ⊢
          cases hs : setLocal fr dst (.word i) <;> simp [hs] at ok ⊢
          exact ih _ _ _ ok
        · simp [guard,bound] at ok
          cases ok
      | branch test yes no =>
        cases hc : operand fr test <;> simp [run,hc] at ok ⊢
        rename_i v
        cases hb : takeFlag v <;> simp [hb] at ok ⊢
        exact ih _ _ _ ok
      | loop head cond step =>
        simpa only [run] using ih _ _ _ ok
      | call dst id args =>
        cases hf : p id <;> simp [run,hf] at ok ⊢
        rename_i callee
        cases ha : args.mapM (arg fr) <;> simp [ha] at ok ⊢
        rename_i inputs
        cases hb : bind callee inputs <;> simp [hb] at ok ⊢
        rename_i cf
        cases hc : run p n cf callee.body with
        | none => simp [hc] at ok
        | some res =>
          obtain ⟨v,ret⟩ := res
          have hnext := ih _ _ _ hc
          simp only [hc,Option.bind_some] at ok
          simp only [hnext,Option.bind_some]
          cases hr : restore fr ret args <;> simp [hr] at ok ⊢
          rename_i caller
          cases hs : setLocal caller dst v <;> simp [hs] at ok ⊢
          exact ih _ _ _ ok
      | ret x => exact ok

theorem extend_run (p : Nat → Option Fn) (fuel extra : Nat) (fr : Frame) (body : List Stmt) (out : Val × Frame)
    (ok : run p fuel fr body = some out) : run p (fuel+extra) fr body = some out := by
  induction extra with
  | zero => exact ok
  | succ n ih => exact extend_one p (fuel+n) fr body out ih

theorem extend_observe (p : Nat → Option Fn) (fuel extra id : Nat) (args : List Val)
    (mutableArg : Option Nat) (result : Val × Option Val) (ok : observe p fuel id args mutableArg = some result) :
    observe p (fuel+extra) id args mutableArg = some result := by
  cases hd : p id <;> simp [observe,hd] at ok ⊢
  rename_i f
  cases hi : bind f args <;> simp [hi] at ok ⊢
  rename_i fr
  cases hr : run p fuel fr f.body with
  | none => simp [hr] at ok
  | some pair =>
    have h := extend_run p fuel extra fr f.body pair hr
    simpa only [hr,h] using ok

/-- The arithmetic in one add_at iteration, with exactly the Core word
operations that can reject overflow or an invalid shift. -/
def digitStep (digit carry : Nat) : Option (Val × Val) := do
  let low ← binary .mask (.word carry) (.word 0xffffffff)
  let next ← binary .add (.word digit) low
  let out ← binary .mask next (.word 0xffffffff)
  let upper ← binary .shr (.word carry) (.word 32)
  let extra ← binary .shr next (.word 32)
  let carryOut ← binary .add upper extra
  return (out, carryOut)

theorem low_word (n : Nat) :
    binary .mask (.word n) (.word 0xffffffff) = some (.word (n % Limbs.base)) := by
  have mask : n &&& 0xffffffff = n % Limbs.base := Nat.and_two_pow_sub_one_eq_mod n 32
  have fit := Nat.mod_lt n (by decide : 0 < Limbs.base)
  have lim : Limbs.base < 2^64 := by decide
  simp [binary, takeWord, word, guard, mask, Nat.lt_trans fit lim]

theorem high_word (n : Nat) (h : n < 2^64) :
    binary .shr (.word n) (.word 32) = some (.word (n / Limbs.base)) := by
  have high : n >>> 32 = n / Limbs.base := Nat.shiftRight_eq_div_pow n 32
  have fit : n / Limbs.base < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) h
  simp [binary, takeWord, word, guard, high, fit]

theorem checked_add (a b : Nat) (fit : a + b < 2^64) :
    binary .add (.word a) (.word b) = some (.word (a+b)) := by
  simp [binary, takeWord, word, guard, fit]

theorem checked_product (a b : Nat) (ha : a < Limbs.base) (hb : b < Limbs.base) :
    binary .mul (.word a) (.word b) = some (.word (a*b)) := by
  have fit : a*b < 2^64 := by
    change a*b < Limbs.base*Limbs.base
    exact Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (by decide : 0 < Limbs.base)
  simp [binary, takeWord, word, guard, fit]

theorem digit_step_exact (d v : Nat) (hd : d < Limbs.base) (hv : v < 2^64) :
    digitStep d v = some (.word ((d + v % Limbs.base) % Limbs.base),
      .word (v / Limbs.base + (d + v % Limbs.base) / Limbs.base)) := by
  obtain ⟨hn, hc, _⟩ := Limbs.carry_limits d v hd hv
  simp [digitStep, low_word, checked_add _ _ hn, high_word _ hv,
    high_word _ hn, checked_add _ _ hc]

end NativeProof.CoreExec
