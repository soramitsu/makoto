import Makoto.V2

/-! Typed rules-2 terms for the projected call families. The five sorts
of free variables have separate interpretations. The one quantified
variable in each element bound is a scoped occurrence, never a free slot. -/
namespace Makoto.S1.Projection

inductive Kind where
  | int | bytes | pair | flag | opt | prop
  deriving DecidableEq

abbrev Kind.denote : Kind → Type
  | .int => Int
  | .bytes => List Int
  | .pair => Int × Int
  | .flag => Bool
  | .opt => Option Int
  | .prop => Prop

inductive E : Kind → Type where
  | num (n : Nat) : E .int
  | iv (n : Nat) : E .int
  | bv (n : Nat) : E .bytes
  | pv (n : Nat) : E .pair
  | fv (n : Nat) : E .flag
  | ov (n : Nat) : E .opt
  | present (x : E .int) : E .opt
  | isSome (x : E .opt) : E .flag
  | optEq (x y : E .opt) : E .prop
  | payload (x : E .opt) (value : E .int) : E .prop
  | flag (b : Bool) : E .flag
  | flagLt (x y : E .int) : E .flag
  | flagGt (x y : E .int) : E .flag
  | flagLe (x y : E .int) : E .flag
  | flagGe (x y : E .int) : E .flag
  | flagIntEq (x y : E .int) : E .flag
  | flagIntNe (x y : E .int) : E .flag
  | bnot (x : E .flag) : E .flag
  | mul (x y : E .int) : E .int
  | bound : E .int
  | add (x y : E .int) : E .int
  | sub (x y : E .int) : E .int
  | field (x : E .pair) (right : Bool) : E .int
  | put (x : E .pair) (right : Bool) (y : E .int) : E .pair
  | len (xs : E .bytes) : E .int
  | get (xs : E .bytes) (k : E .int) : E .int
  | update (xs : E .bytes) (k x : E .int) : E .bytes
  | listSet (xs : E .bytes) (k x : E .int) : E .bytes
  | slice (xs : E .bytes) (lo hi : E .int) : E .bytes
  | splice (xs : E .bytes) (lo hi : E .int) (ys : E .bytes) : E .bytes
  | eq (x y : E .int) : E .prop
  | ne (x y : E .int) : E .prop
  | bytesEq (x y : E .bytes) : E .prop
  | pairEq (x y : E .pair) : E .prop
  | flagEq (x y : E .flag) : E .prop
  | lt (x y : E .int) : E .prop
  | le (x y : E .int) : E .prop
  | gt (x y : E .int) : E .prop
  | and (x y : E .prop) : E .prop
  | or (x y : E .prop) : E .prop
  | imp (x y : E .prop) : E .prop
  | every (body : E .prop) : E .prop
  | negSucc (n : Nat) : E .int
  | tdiv (x y : E .int) : E .int
  | tmod (x y : E .int) : E .int
  | pnot (x : E .prop) : E .prop
  deriving DecidableEq

structure Env where
  ints : Nat → Int := fun _ => 0
  lists : Nat → List Int := fun _ => []
  pairs : Nat → Int × Int := fun _ => (0,0)
  flags : Nat → Bool := fun _ => false
  options : Nat → Option Int := fun _ => none

def E.eval (ρ : Env) (w : Int) : {k : Kind} → E k → k.denote
  | _,.num n => (↑n : Int)
  | _,.negSucc n => Int.negSucc n
  | _,.iv n => ρ.ints n
  | _,.bv n => ρ.lists n
  | _,.pv n => ρ.pairs n
  | _,.fv n => ρ.flags n
  | _,.ov n => ρ.options n
  | _,.present x => some (x.eval ρ w)
  | _,.isSome x => (x.eval ρ w : Option Int).isSome
  | _,.optEq a b => a.eval ρ w = b.eval ρ w
  | _,.payload a b => match (a.eval ρ w : Option Int) with
      | some x => x = b.eval ρ w
      | none => True
  | _,.flag b => b
  | _,.flagLt a b => decide ((a.eval ρ w : Int) < b.eval ρ w)
  | _,.flagGt a b => decide ((a.eval ρ w : Int) > b.eval ρ w)
  | _,.flagLe a b => decide ((a.eval ρ w : Int) ≤ b.eval ρ w)
  | _,.flagGe a b => decide ((a.eval ρ w : Int) ≥ b.eval ρ w)
  | _,.flagIntEq a b => decide ((a.eval ρ w : Int) = b.eval ρ w)
  | _,.flagIntNe a b => decide ((a.eval ρ w : Int) ≠ b.eval ρ w)
  | _,.bnot x => !(x.eval ρ w : Bool)
  | _,.mul a b => (a.eval ρ w : Int) * b.eval ρ w
  | _,.bound => w
  | _,.add a b => (a.eval ρ w : Int) + b.eval ρ w
  | _,.sub a b => (a.eval ρ w : Int) - b.eval ρ w
  | _,.field a r => if r then (a.eval ρ w : Int × Int).2 else (a.eval ρ w : Int × Int).1
  | _,.put a r b =>
    let p : Int × Int := a.eval ρ w
    if r then (p.1,b.eval ρ w) else (b.eval ρ w,p.2)
  | _,.len a => Makoto.Seq.len (a.eval ρ w : List Int)
  | _,.get a k => Makoto.Seq.get (a.eval ρ w : List Int) (k.eval ρ w)
  | _,.update a k v => Makoto.Seq.update (a.eval ρ w : List Int) (k.eval ρ w) (v.eval ρ w)
  | _,.listSet a k v => V2.list_set (a.eval ρ w : List Int) (k.eval ρ w) (v.eval ρ w)
  | _,.slice a l h => V2.list_slice (a.eval ρ w : List Int) (l.eval ρ w) (h.eval ρ w)
  | _,.splice a l h b =>
    V2.list_splice (a.eval ρ w : List Int) (l.eval ρ w) (h.eval ρ w) (b.eval ρ w)
  | _,.eq a b => a.eval ρ w = b.eval ρ w
  | _,.ne a b => a.eval ρ w ≠ b.eval ρ w
  | _,.bytesEq a b => a.eval ρ w = b.eval ρ w
  | _,.pairEq a b => a.eval ρ w = b.eval ρ w
  | _,.flagEq a b => a.eval ρ w = b.eval ρ w
  | _,.lt a b => (a.eval ρ w : Int) < b.eval ρ w
  | _,.le a b => (a.eval ρ w : Int) ≤ b.eval ρ w
  | _,.gt a b => (a.eval ρ w : Int) > b.eval ρ w
  | _,.and a b => a.eval ρ w ∧ b.eval ρ w
  | _,.or a b => a.eval ρ w ∨ b.eval ρ w
  | _,.imp a b => a.eval ρ w → b.eval ρ w
  | _,.every a => ∀ j, a.eval ρ j
  | _,.tdiv a b => (a.eval ρ w : Int).tdiv (b.eval ρ w)
  | _,.tmod a b => (a.eval ρ w : Int).tmod (b.eval ρ w)
  | _,.pnot a => ¬ a.eval ρ w

abbrev Decl := String × Kind

def E.scoped (bs : List Decl) (inner : Bool) (signed : Bool := false) : {k : Kind} → E k → Bool
  | _,.num _ | _,.flag _ => true
  | _,.negSucc _ => signed
  | _,.fv n => bs[n]?.map Prod.snd == some .flag
  | _,.ov n => bs[n]?.map Prod.snd == some .opt
  | _,.iv n => bs[n]?.map Prod.snd == some .int
  | _,.bv n => bs[n]?.map Prod.snd == some .bytes
  | _,.pv n => bs[n]?.map Prod.snd == some .pair
  | _,.bound => inner
  | _,.bnot a | _,.field a _ | _,.len a | _,.isSome a | _,.present a => a.scoped bs inner signed
  | _,.optEq a b | _,.payload a b
  | _,.mul a b | _,.add a b | _,.ne a b | _,.sub a b | _,.put a _ b | _,.get a b | _,.eq a b
  | _,.bytesEq a b | _,.pairEq a b
  | _,.flagEq a b | _,.flagLt a b | _,.flagGt a b
  | _,.flagLe a b | _,.flagGe a b | _,.flagIntEq a b | _,.flagIntNe a b
  | _,.lt a b | _,.le a b | _,.gt a b | _,.and a b | _,.or a b | _,.imp a b =>
    a.scoped bs inner signed && b.scoped bs inner signed
  | _,.update a b c | _,.listSet a b c | _,.slice a b c =>
    a.scoped bs inner signed && b.scoped bs inner signed && c.scoped bs inner signed
  | _,.splice a b c d =>
    a.scoped bs inner signed && b.scoped bs inner signed && c.scoped bs inner signed && d.scoped bs inner signed
  | _,.every a => !inner && a.scoped bs true signed
  | _,.tdiv a b | _,.tmod a b => signed && a.scoped bs inner signed && b.scoped bs inner signed
  | _,.pnot a => a.scoped bs inner signed

structure Row where
  id : String
  kind : String
  vars : List Decl
  hyps : List (E .prop)
  claim : E .prop
  deriving DecidableEq

def Holds (ρ : Env) (xs : List (E .prop)) : Prop := ∀ h ∈ xs, h.eval ρ 0
def Row.valid (r : Row) := ∀ ρ, Holds ρ r.hyps → r.claim.eval ρ 0
def Valid (gs : List Row) := ∀ r ∈ gs, r.valid

end Makoto.S1.Projection
