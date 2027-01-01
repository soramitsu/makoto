/-! Operations of the Makoto statements in the certificate writer. `none` is a
run that stops: a failed check of an index, a range, an overflow or a
division, a refused reservation followed by its assertion, or a loop that
needs more steps than `fuel`. Numbers are natural numbers, and every
operation that can leave the 64 bits is checked. -/
namespace NativeProof.WriterMachine

abbrev Bytes := List UInt8

/-- The reads of a parsed JSON document. A node is a number. A read outside
of the document stops the program, so every node that a finished run reads
has a value here. -/
structure Document where
  kind : Nat → Nat
  first : Nat → Nat
  next : Nat → Nat
  size : Nat → Nat
  value : Nat → Int
  text : Nat → Bytes
  is_true : Nat → Bool
  key_is : Nat → Bytes → Bool

/-- What the functions take from outside: whether a reservation of n more
items succeeds for a vector of a length, the number of rounds of a `while`
loop, and the reader of JSON text. -/
structure Env where
  grow : Nat → Nat → Bool
  fuel : Nat
  utf8_problem : Bytes → Option Bytes
  new : Option Document
  parse : Bytes → Document → Bytes → Option (Nat × Document × Bytes)

def reserve (e : Env) (out : List α) (n : Nat) : Option Unit := if e.grow out.length n then some () else none
def add (a b : Nat) : Option Nat := if a + b < 2^64 then some (a + b) else none
def sub (a b : Nat) : Option Nat := if b ≤ a then some (a - b) else none
def mul (a b : Nat) : Option Nat := if a * b < 2^64 then some (a * b) else none
def div (a b : Nat) : Option Nat := if b = 0 then none else some (a / b)
def rem (a b : Nat) : Option Nat := if b = 0 then none else some (a % b)
/-- The subtraction `-%` modulo 2^64. -/
def wrapSub (a b : Nat) : Nat := (a + (2^64 - b % 2^64)) % 2^64
def toByte (a : Nat) : Option Nat := if a < 256 then some a else none
def toWord (a : Int) : Option Nat := if 0 ≤ a ∧ a < 2^64 then some a.toNat else none
/-- The conversion `as%` modulo 2^64. -/
def wrapWord (a : Int) : Nat := (a % 2^64).toNat
def byte (a : Nat) : UInt8 := UInt8.ofNat a
def item (xs : List Nat) (i : Nat) : Option Nat := xs[i]?
def item8 (xs : Bytes) (i : Nat) : Option Nat := xs[i]?.map UInt8.toNat
def slice (xs : List α) (a b : Nat) : Option (List α) :=
  if a ≤ b ∧ b ≤ xs.length then some ((xs.take b).drop a) else none

/-- `for i in 0..n` without a `return` in its body. -/
def eachFrom (body : Nat → σ → Option σ) : Nat → Nat → σ → Option σ
  | 0, _, s => some s
  | n+1, i, s => (body i s).bind (eachFrom body n (i+1))
def each (n : Nat) (body : Nat → σ → Option σ) (s : σ) : Option σ := eachFrom body n 0 s

/-- One step of a loop that can leave its function. -/
inductive Flow (σ ρ : Type) where
  | more (s : σ)
  | done (r : ρ)
def scanFrom (body : Nat → σ → Option (Flow σ ρ)) : Nat → Nat → σ → Option (Flow σ ρ)
  | 0, _, s => some (.more s)
  | n+1, i, s => (body i s).bind fun
    | .more s => scanFrom body n (i+1) s
    | .done r => some (.done r)
def scan (n : Nat) (body : Nat → σ → Option (Flow σ ρ)) (s : σ) : Option (Flow σ ρ) := scanFrom body n 0 s
/-- The statements after such a loop. `leave` passes a returned value on. -/
def after (leave : ρ → Option τ) (x : Option (Flow σ ρ)) (next : σ → Option τ) : Option τ :=
  x.bind fun
    | .more s => next s
    | .done r => leave r

/-- `while`. Every round uses one unit of fuel. -/
def loop (cond : σ → Option Bool) (body : σ → Option σ) : Nat → σ → Option σ
  | 0, _ => none
  | n+1, s => (cond s).bind fun c => if c then (body s).bind (loop cond body n) else some s
/-- `while` with a `return` in its body. -/
def spin (cond : σ → Option Bool) (body : σ → Option (Flow σ ρ)) : Nat → σ → Option (Flow σ ρ)
  | 0, _ => none
  | n+1, s => (cond s).bind fun c => if c then (body s).bind fun
    | .more s => spin cond body n s
    | .done r => some (.done r)
    else some (.more s)

end NativeProof.WriterMachine
