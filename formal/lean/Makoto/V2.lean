import Makoto.Prelude

/-! Rules 2 carriers and list operations (A1 §11). Version 1 modules
continue to import Makoto.Prelude alone. -/

namespace Makoto.V2

structure Vec (α : Type) where
  elems : List α
  cap : Int
  deriving DecidableEq

variable {α : Type}

instance : Inhabited (Vec α) := ⟨⟨[], 0⟩⟩

def cap (v : Vec α) : Int := v.cap

def list_set (xs : List α) (i : Int) (x : α) : List α :=
  Makoto.Seq.update xs i x

def list_slice (xs : List α) (lo hi : Int) : List α :=
  (xs.drop lo.toNat).take (hi - lo).toNat

def list_splice (xs : List α) (lo hi : Int) (ys : List α) : List α :=
  xs.take lo.toNat ++ ys ++ xs.drop hi.toNat

/- Mathematical sets and maps have function carriers. The length of a
finite set is the length of a duplicate-free listing of its members.
No ordering or executable equality is required of the element type. -/
noncomputable section
open scoped Classical

namespace Set

def empty : α → Bool := fun _ => false

def contains (s : α → Bool) (x : α) : Bool := s x

def insert (s : α → Bool) (x : α) : α → Bool :=
  fun y => if y = x then true else s y

def remove (s : α → Bool) (x : α) : α → Bool :=
  fun y => if y = x then false else s y

def finite (s : α → Bool) : Prop :=
  ∃ xs : List α, ∀ x, s x = true ↔ x ∈ xs

def listing (s : α → Bool) (xs : List α) : Prop :=
  xs.Nodup ∧ ∀ x, s x = true ↔ x ∈ xs

def len (s : α → Bool) : Int :=
  if h : ∃ xs, listing s xs then (Classical.choose h).length else 0

end Set

namespace Map

variable {β : Type}

def empty : α → Option β := fun _ => none

def get (m : α → Option β) (k : α) : Option β := m k

def insert (m : α → Option β) (k : α) (v : β) : α → Option β :=
  fun j => if j = k then some v else m j

def remove (m : α → Option β) (k : α) : α → Option β :=
  fun j => if j = k then none else m j

def contains (m : α → Option β) (k : α) : Bool := (m k).isSome

def dom (m : α → Option β) : α → Bool := contains m

def len (m : α → Option β) : Int := Set.len (dom m)

end Map
end
end Makoto.V2

/-- Only the status of a pure lookup in a byte snapshot. There is no
    equation relating two observations of the live environment. -/
opaque Makoto.V2.Env.lookup : List Int → List Int → Int

/-- H4 gives a function of the complete input bytes on success. No
definition, injectivity, or guarantee of success is available to proofs. -/
opaque Makoto.V2.Host.os_x25519_public : List Int → List Int

opaque Makoto.V2.Host.os_x25519_shared : List Int → List Int → List Int

opaque Makoto.V2.Host.os_mlkem768_public : List Int → List Int

opaque Makoto.V2.Host.os_mlkem768_decap : List Int → List Int → List Int

/-- Key, nonce, used associated data and its length, used plaintext and its length. -/
opaque Makoto.V2.Host.os_chacha_seal : List Int → List Int → List Int → Int → List Int → Int → List Int

/-- The last byte input includes the authentication tag. -/
opaque Makoto.V2.Host.os_chacha_open : List Int → List Int → List Int → Int → List Int → Int → List Int

/-- Used password, its length, salt, memory, time and lanes. -/
opaque Makoto.V2.Host.os_argon2id : List Int → Int → List Int → Int → Int → Int → List Int

/-- Key, used message, its length, domain separation tag and augmentation. -/
opaque Makoto.V2.Host.os_bls_sign : List Int → List Int → Int → List Int → List Int → List Int
