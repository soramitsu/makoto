import LocalWireHex
import LocalWireLookup

/-!
Given only the kinds of the fields, read the entire observed byte
sequence. A short or long vector of fields or records cannot pass.
The decoder accepts exactly the canonical serialization. It does not
take a predicted address, digit, byte image, tag or branch as input.
-/
namespace NativeProof.LocalWireReader
open LocalWire (Atom Kind Row Rows kind field fields fits parse good)

def both {α β γ : Type} (f : α → β → Option γ) : List α → List β → Option (List γ)
  | [], [] => some []
  | a :: as, b :: bs => do
    let x ← f a b
    return x :: (← both f as bs)
  | _, _ => none

private theorem paired {α β γ : Type} {f : α → β → Option γ}
    {left : γ → α} {right : γ → β} {test : γ → Bool}
    (h : ∀ a b x, f a b = some x ↔ a = left x ∧ b = right x ∧ test x = true)
    (as : List α) (bs : List β) (xs : List γ) :
    both f as bs = some xs ↔ as = xs.map left ∧ bs = xs.map right ∧ xs.all test = true := by
  induction xs generalizing as bs with
  | nil =>
    cases as <;> cases bs <;> simp [both, Option.bind_eq_some_iff]
  | cons x xs ih =>
    cases as with
    | nil => cases bs <;> simp [both]
    | cons a as =>
      cases bs with
      | nil => simp [both]
      | cons b bs =>
        have step : both f (a :: as) (b :: bs) = some (x :: xs) ↔
            f a b = some x ∧ both f as bs = some xs := by
          cases eq : f a b <;> cases rest : both f as bs <;> simp [both, eq, rest]
        rw [step, h, ih]
        simp only [List.map_cons, List.cons.injEq, List.all_cons, Bool.and_eq_true]
        exact ⟨fun ⟨⟨a,b,c⟩,d,e,g⟩ => ⟨⟨a,d⟩,⟨b,e⟩,c,g⟩,
          fun ⟨⟨a,d⟩,⟨b,e⟩,c,g⟩ => ⟨⟨a,b,c⟩,d,e,g⟩⟩

theorem atom (k : Kind) (xs : LocalFrame.Field) (a : Atom) :
    parse k xs = some a ↔ k = kind a ∧ xs = field a ∧ fits a = true := by
  constructor
  · intro accepted
    cases k with
    | tag =>
      match xs with
      | [b] =>
        rw [parse] at accepted
        split at accepted
        · cases accepted
          simp [kind, field, fits, *]
        · contradiction
      | [] | _ :: _ :: _ => contradiction
    | num =>
      obtain ⟨n, dec, rfl⟩ := Option.map_eq_some_iff.mp accepted
      obtain ⟨rfl,lt⟩ := LocalDecimal.decode_iff.mp dec
      exact ⟨rfl,rfl,decide_eq_true lt⟩
    | image =>
      obtain ⟨bs, dec, rfl⟩ := Option.map_eq_some_iff.mp accepted
      exact ⟨rfl, LocalWireBytes.hex_iff.mp dec, rfl⟩
  · rintro ⟨rfl,rfl,h⟩
    exact LocalWire.typed _ h

def schema (rs : Rows) := rs.map (List.map kind)

def decode (ks : List (List Kind)) (raw : List Nat) : Option Rows :=
  (LocalFrame.read raw).bind (both (both parse) ks)

theorem decode_iff {ks : List (List Kind)} {bs : List Nat} {rs : Rows} :
    decode ks bs = some rs ↔
      ks = schema rs ∧ bs = LocalFrame.render (fields rs) ∧ good rs = true := by
  have row := paired (f := parse) (left := kind) (right := field) (test := fits) atom
  have file := paired (f := both parse) (left := List.map kind) (right := List.map field)
    (test := fun r => r.all fits) row
  rw [decode, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨lines, read, checked⟩
    obtain ⟨shape, rfl, fit⟩ := (file _ _ _).mp checked
    obtain ⟨eq, valid⟩ := LocalFrame.read_iff.mp read
    refine ⟨shape, eq, List.all_eq_true.mpr ?_⟩
    intro r mem
    have line := List.all_eq_true.mp valid _ (List.mem_map_of_mem mem)
    exact Bool.and_eq_true_iff.mpr ⟨by simpa using (Bool.and_eq_true_iff.mp line).1,
      List.all_eq_true.mp fit r mem⟩
  · rintro ⟨rfl,rfl,ok⟩
    refine ⟨_, LocalFrame.read_iff.mpr ⟨rfl, LocalWire.framed ok⟩, (file _ _ _).mpr ?_⟩
    exact ⟨rfl,rfl,List.all_eq_true.mpr fun r mem =>
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok r mem)).2⟩

theorem recover {ns : List Nat} {bound : Rows → Bool} {result : Option Rows}
    (checked : LocalWireLookup.check ns bound result = true) :
    ∃ rs, result = some rs ∧ bound rs = true ∧
      decode (schema rs) (LocalWire.bytes ns) = some rs := by
  obtain ⟨rs,rfl,ok,seen⟩ := LocalWireLookup.verify checked
  simp only [LocalWireLookup.check, Bool.and_eq_true] at checked
  exact ⟨rs,rfl,ok,decode_iff.mpr ⟨rfl, LocalWire.exactBytes seen, checked.1.2⟩⟩

theorem unique {ks : List (List Kind)} {bs : List Nat} {xs ys : Rows}
    (x : decode ks bs = some xs) (y : decode ks bs = some ys) : xs = ys :=
  Option.some.inj (x.symm.trans y)

theorem controls :
    let valid := [[Kind.tag, .num, .num, .tag]]
    let raw := [85,32,49,32,49,32,81,10]
    (decode valid raw).isSome = true ∧
    (decode valid (raw ++ raw)).isNone = true ∧ (decode (valid ++ valid) raw).isNone = true ∧
    (decode [[.tag, .num, .num]] raw).isNone = true ∧
    (decode [[.tag, .num, .num, .tag, .tag]] raw).isNone = true ∧
    (decode valid [85,32,48,49,32,49,32,81,10]).isNone = true ∧
    (decode valid [85,32,49,32,49,32,81,13,10]).isNone = true := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``atom
  checkNativeProofAxioms ``decode_iff
  checkNativeProofAxioms ``recover
  checkNativeProofAxioms ``unique
  checkNativeProofAxioms ``controls

end NativeProof.LocalWireReader
