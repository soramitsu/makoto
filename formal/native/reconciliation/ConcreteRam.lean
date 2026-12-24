import Std

/- External byte RAM. Addresses are unsigned 64-bit words. The C runtime
   computes addr+i even when the original Sail address was narrower. -/
namespace NiuePay.ConcreteRam
set_option autoImplicit false

abbrev Address := BitVec 64
abbrev Byte := BitVec 8
abbrev Memory := Address → Byte

def loc (a : Address) (i : Nat) : Address := a + BitVec.ofNat 64 i
def digit (x i : Nat) : Byte := BitVec.ofNat 8 (x / 256^i)
def put (m : Memory) (a : Address) (v : Byte) : Memory := fun p => if p = a then v else m p

theorem locEquation (a : Address) (i : Nat) :
    (loc a i).toNat = (a.toNat + i) % 2^64 := by
  rw [loc, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]

theorem locNext (a : Address) (i : Nat) : loc a (i+1) = loc (a+1) i := by
  unfold loc
  rw [Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

theorem locZero (a : Address) : loc a 0 = a := by
  simp [loc]

theorem noAlias (a : Address) {i j : Nat} (lt : i < j) (bound : j < 2^64) :
    loc a i ≠ loc a j := by
  have cancel (x y : Address) (e : a + x = a + y) : x = y := by bv_decide
  intro eq
  have same := congrArg BitVec.toNat (cancel _ _ eq)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound,
      Nat.mod_eq_of_lt (Nat.lt_trans lt bound)] at same
  exact Nat.ne_of_lt lt same

inductive Access where
  | read (address : Address) (value : Byte)
  | write (address : Address) (value : Byte)
  deriving DecidableEq, Repr

def replay : Memory → List Access → Option Memory
  | m, [] => some m
  | m, .read p v :: rest => if m p = v then replay m rest else none
  | m, .write p v :: rest => replay (put m p v) rest

inductive Checked : Memory → List Access → Memory → Prop where
  | nil (m : Memory) : Checked m [] m
  | load {m t s p v} : m p = v → Checked m t s → Checked m (.read p v :: t) s
  | store {m t s p v} : Checked (put m p v) t s → Checked m (.write p v :: t) s

theorem exactReplay (m s : Memory) (t : List Access) :
    replay m t = some s ↔ Checked m t s := by
  induction t generalizing m with
  | nil =>
    constructor
    · intro eq
      simp [replay] at eq
      subst s
      exact .nil _
    · intro valid
      cases valid
      rfl
  | cons e rest ih =>
    cases e with
    | read p v =>
      constructor
      · intro eq
        rw [replay] at eq
        split at eq
        · exact .load (by assumption) ((ih m).mp eq)
        · contradiction
      · intro valid
        cases valid with
        | load h tail => simpa only [replay,if_pos h] using (ih m).mpr tail
    | write p v =>
      constructor
      · intro eq
        exact .store ((ih _).mp eq)
      · intro valid
        cases valid with
        | store tail => exact (ih _).mpr tail

theorem appendReplay (m : Memory) (first second : List Access) :
    replay m (first ++ second) = (replay m first).bind (fun s => replay s second) := by
  induction first generalizing m with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | read p v =>
      by_cases eq : m p = v <;> simp [replay,eq,ih]
    | write p v => exact ih _

theorem writeRead (m : Memory) (p : Address) (x y : Byte) :
    (replay m [.write p x, .read p y]).isSome = true ↔ x = y := by
  by_cases eq : x = y <;> simp [replay,put,eq]

#print axioms locEquation
#print axioms locNext
#print axioms noAlias
#print axioms exactReplay
#print axioms appendReplay
#print axioms writeRead
end NiuePay.ConcreteRam
