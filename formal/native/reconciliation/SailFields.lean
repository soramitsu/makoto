import Std

/-! Argument translation at the ordinary A64 decoder boundary. The source
uses Slice, the generated C masks the shifted opcode with a right shift of
UINT64_MAX. The two readers supply the operands of those operations in
their original order. Additional guards (including SEE constraints external
to a group) can further restrict which handler calls actually occur. -/
namespace NiuePay.SailFields
set_option autoImplicit false

abbrev Field := Nat × Nat

structure Clause where
  tag : Nat
  mask : Nat
  value : Nat
  fields : List Field
  deriving DecidableEq

abbrev Call := Nat × List Nat

def slice (word : Nat) (f : Field) := word / 2^f.1 % 2^f.2

def extract (word : Nat) (f : Field) :=
  ((2^64-1) >>> f.1) &&& (word >>> f.2)

def normalize (c : Clause) : Clause :=
  {c with fields := c.fields.map fun f => (f.2, 64-f.1)}

def safe (c : Clause) : Bool :=
  c.fields.all fun f => decide (32 ≤ f.1 ∧ f.1 < 64 ∧ f.2 + (64-f.1) ≤ 32)

def matchesWord (word see : Nat) (allow : Nat → Bool) (c : Clause) :=
  decide (see < c.tag) && (word &&& c.mask == c.value) && allow c.tag

def dispatch (read : Nat → Field → Nat) (table : List Clause) (word see : Nat)
    (allow : Nat → Bool) : Option Call :=
  (table.find? (matchesWord word see allow)).map fun c => (c.tag, c.fields.map (read word))

/-- The bounded shift count is checked directly, independently of the
source width. The mask equality is a small closed kernel computation. -/
theorem ones (n : Nat) (h : n < 64) : (2^64-1 : Nat) >>> n = 2^(64-n)-1 := by
  have all : ∀ i : Fin 64, (2^64-1 : Nat) >>> i.val = 2^(64-i.val)-1 := by decide +kernel
  exact all ⟨n,h⟩

theorem argument (w : Nat) (f : Field) (h : f.1 < 64) :
    extract w f = slice w (f.2,64-f.1) := by
  simp only [extract,ones _ h,Nat.and_comm (2^(64-f.1)-1),Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow,slice]

theorem bounded (c : Clause) (ok : safe c = true) (f : Field) (hit : f ∈ c.fields) :
    f.1 < 64 ∧ f.2 < 32 ∧ 0 < 64-f.1 ∧ f.2 + (64-f.1) ≤ 32 := by
  have := of_decide_eq_true (List.all_eq_true.mp ok f hit)
  omega

def agrees (s c : List Clause) := c.all safe && decide (c.map normalize = s)

/-- Works for overlapping patterns, retries at higher SEE values and
any shared additional predicate. An absent call agrees too. -/
theorem translated {s c : List Clause} (ok : agrees s c = true)
    (w see : Nat) (allow : Nat → Bool) :
    dispatch extract c w see allow = dispatch slice s w see allow := by
  obtain ⟨valid,eq⟩ := Bool.and_eq_true_iff.mp ok
  rw [← of_decide_eq_true eq]
  clear eq ok
  induction c with
  | nil => rfl
  | cons a cs ih =>
    rw [List.all_cons] at valid
    obtain ⟨good,rest⟩ := Bool.and_eq_true_iff.mp valid
    simp only [dispatch,List.map_cons,List.find?_cons]
    have guard : matchesWord w see allow (normalize a) = matchesWord w see allow a := rfl
    rw [guard]
    split
    · simp only [Option.map_some,normalize,List.map_map,Option.some.injEq,Prod.mk.injEq,true_and]
      exact List.map_congr_left (fun f hf => argument w f (bounded a good f hf).1)
    · exact ih rest

theorem controls :
    let a : Clause := ⟨69,0xff000010,0x54000000,[(0,4),(5,19)]⟩
    let b : Clause := ⟨69,0xff000010,0x54000000,[(60,0),(45,5)]⟩
    agrees [a] [b] = true ∧ agrees [a] [{b with fields := [(45,5),(60,0)]}] = false ∧
    agrees [a] [{b with fields := [(60,0),(46,5)]}] = false ∧
    agrees [a] [{b with mask := 0xff000000}] = false ∧
    agrees [a] [{b with tag := 70}] = false ∧
    safe {b with fields := [(64,0)]} = false ∧ safe {b with fields := [(32,1)]} = false ∧
    dispatch slice [a] 0x54000041 69 (fun _ => true) = none ∧
    dispatch extract [b] 0x54000041 0 (fun _ => true) = some (69,[1,2]) := by decide +kernel

#print axioms ones
#print axioms argument
#print axioms bounded
#print axioms translated
#print axioms controls
end NiuePay.SailFields
