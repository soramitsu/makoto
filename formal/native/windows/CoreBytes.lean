/- An untrusted JSON tree is a witness for the released bytes. Check it by
   serializing all fields, including the specifications and source spans.
   Packing as (length, little-endian natural) keeps large comparisons cheap. -/
import CoreJson
import Lean

namespace Windows.CoreBytes

open NativeProof.CoreJson

-- Keep reduction of the complete decoded program out of the elaborator.
-- Submit Eq.refl directly to the kernel for this closed equality. A change
-- to any executable operand must fail when the programs differ.
open Lean Meta Elab Tactic in
elab "core_refl" : tactic => do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (_, _, rhs) := target.eq? | throwError "expected a Core equality"
  let proof ← withOptions (Elab.async.set · false) do
    mkAuxLemma [] target (← mkEqRefl rhs)
  goal.assign (mkConst proof)
  replaceMainGoal []

abbrev Bytes := Nat × Nat

private def cat (l r : Bytes) : Bytes := (l.1 + r.1, l.2 + (r.2 <<< (8 * l.1)))

private def byte (n : Nat) : Bytes := (1, n)

private def decimal : Nat → Nat → Option Bytes
  | 0, _ => none
  | k+1, n => do
    let last := byte (48 + n % 10)
    if n < 10 then return last
    return cat (← decimal k (n / 10)) last

-- The ten releases need only printable, unescaped ASCII. In particular a
-- key or value cannot inject a quote, a backslash or a control character.
private def quoted (s : String) : Option Bytes := do
  let chars := s.toList
  guard (chars.all fun c => 32 ≤ c.toNat && c.toNat ≤ 126 && c.toNat != 34 && c.toNat != 92)
  let text := chars.foldr (fun c acc => cat (byte c.toNat) acc) (byte 34)
  return cat (byte 34) text

private def contents (bs : List Bytes) : Bytes :=
  bs.foldr (fun x acc => cat x (if acc.1 == 0 then acc else cat (byte 44) acc)) (0,0)

private def bracket (first last : Nat) (items : List Bytes) : Bytes :=
  cat (byte first) (cat (contents items) (byte last))

def encode : Nat → J → Option Bytes
  | 0, _ => none
  | k+1, j => do
    match j with
    | .nil => return (4, 0x6c6c756e)
    | .bool true => return (4, 0x65757274)
    | .bool false => return (5, 0x65736c6166)
    | .nat n => decimal 20 n
    | .str s => quoted s
    | .arr xs => return bracket 91 93 (← xs.mapM (encode k))
    | .obj xs =>
      let fields ← xs.mapM fun (key, value) => do
        return cat (← quoted key) (cat (byte 58) (← encode k value))
      return bracket 123 125 fields

-- The literal below is the complete JSON {"a":[1,false,null],"b":"ok"}.
example : encode 3 (.obj [("a", .arr [.nat 1, .bool false, .nil]), ("b", .str "ok")]) =
    some (29, 0x7d226b6f223a2262222c5d6c6c756e2c65736c61662c315b3a2261227b) := by decide +kernel
example : encode 2 (.arr [.arr [.nat 0]]) = none := by decide +kernel
example : encode 2 (.obj [("\"", .nil)]) = none := by decide +kernel
example : encode 2 (.str "\\") = none := by decide +kernel
example : encode 2 (.str "\n") = none := by decide +kernel
example : encode 2 (.nat (10^20)) = none := by decide +kernel

-- Left inverse on the image of encode. These functions can return arbitrary
-- values for other inputs. The release check still requires exact re-encoding.
private def first (s : Bytes) := s.2 % 256
private def rest (s : Bytes) : Bytes := (s.1 - 1, s.2 / 256)

private theorem first_cat {b : Nat} (hb : b < 256) (r : Bytes) :
    first (cat (byte b) r) = b := by
  change (b + (r.2 <<< (8 * 1))) % 256 = b
  rw [Nat.shiftLeft_eq, Nat.mul_comm r.2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

private theorem rest_cat {b : Nat} (hb : b < 256) (r : Bytes) :
    rest (cat (byte b) r) = r := by
  apply Prod.ext
  · simp [rest, cat, byte]
  · change (b + (r.2 <<< (8 * 1))) / 256 = r.2
    rw [Nat.shiftLeft_eq, Nat.mul_comm r.2, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem assoc (a b c : Bytes) :
    cat (cat a b) c = cat a (cat b c) := by
  simp only [cat, Nat.shiftLeft_eq, Nat.mul_add, Nat.pow_add, Nat.add_mul, Nat.add_assoc,
    Nat.mul_assoc]
  rw [Nat.mul_comm (2 ^ (8 * a.1))]

private theorem zero_cat (s : Bytes) : cat (0, 0) s = s := by
  simp [cat]

private theorem cat_zero (s : Bytes) : cat s (0,0) = s := by
  simp [cat]

private def isDigit (s : Bytes) : Bool := 48 ≤ first s && first s < 58

private def number : Nat → Bytes → Nat → Nat × Bytes
  | 0, s, n => (n,s)
  | k+1, s, n =>
    if isDigit s then number k (rest s) (10*n + (first s - 48))
    else (n,s)

private theorem number_step (fuel n d : Nat) (hd : d < 10) (r : Bytes) :
    number (fuel + 1) (cat (byte (48 + d)) r) n = number fuel r (10*n + d) := by
  have small : 48 + d < 256 := by omega
  simp [number, isDigit, first_cat small, rest_cat small, show 48 + d < 58 by omega]

private theorem number_read {n k : Nat} {b : Bytes} (ok : decimal k n = some b) :
    ∀ fuel r, number (fuel + b.1) (cat b r) 0 = number fuel r n := by
  induction k generalizing b n with
  | zero => contradiction
  | succ k ih =>
    intro fuel r
    simp only [decimal] at ok
    split at ok
    · rename_i single
      cases ok
      rw [Nat.mod_eq_of_lt single]
      simpa using number_step fuel 0 n single r
    · simp only [pure_bind] at ok
      obtain ⟨before, prev, eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      rw [assoc]
      change number (fuel + (before.1 + 1)) _ _ = _
      rw [Nat.add_comm before.1, ← Nat.add_assoc, ih prev, number_step _ _ _ (by omega),
        Nat.div_add_mod]

private theorem number_start {n k : Nat} {b : Bytes} (ok : decimal k n = some b) :
    0 < b.1 ∧ ∀ r, 48 ≤ first (cat b r) ∧ first (cat b r) < 58 := by
  induction k generalizing b n with
  | zero => contradiction
  | succ k ih =>
    simp only [decimal] at ok
    split at ok
    · cases ok
      refine ⟨Nat.zero_lt_succ _, fun r => ?_⟩
      rw [first_cat (by omega)]
      omega
    · simp only [pure_bind] at ok
      obtain ⟨before, prev, eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      refine ⟨Nat.zero_lt_succ _, fun r => ?_⟩
      rw [assoc]
      exact (ih prev).2 _

private def characters : Nat → Bytes → List Char × Bytes
  | 0, s => ([],s)
  | k+1, s =>
    if first s = 34 then ([], rest s)
    else
      let (cs, r) := characters k (rest s)
      (Char.ofNat (first s) :: cs, r)

private def text (fuel : Nat) (s : Bytes) : String × Bytes :=
  let (cs, r) := characters fuel (rest s)
  (String.ofList cs, r)

private theorem characters_read (cs : List Char)
    (ok : (cs.all fun c => 32 ≤ c.toNat && c.toNat ≤ 126 && c.toNat != 34 && c.toNat != 92) = true)
    (fuel : Nat) (le : cs.length < fuel) (r : Bytes) :
    characters fuel (cat (cs.foldr (fun c acc => cat (byte c.toNat) acc) (byte 34)) r) =
      (cs,r) := by
  induction cs generalizing fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ k => simp [characters, first_cat (b := 34) (by decide), rest_cat (b := 34) (by decide)]
  | cons c cs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    have h := ok.1
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    have valid : c.toNat < 256 := by omega
    have neq : c.toNat ≠ 34 := by omega
    cases fuel with
    | zero => omega
    | succ k =>
      rw [List.foldr_cons, assoc, characters, first_cat valid, if_neg neq, rest_cat valid,
        ih ok.2 _ (by simpa using le), Char.ofNat_toNat]

private theorem quoted_read {s : String} {b : Bytes} (ok : quoted s = some b) (r : Bytes) :
    0 < b.1 ∧ first (cat b r) = 34 ∧
      ∀ fuel, s.toList.length < fuel → text fuel (cat b r) = (s,r) := by
  unfold quoted at ok
  simp only [guard] at ok
  split at ok
  · rename_i valid
    cases ok
    rw [assoc, first_cat (by decide)]
    refine ⟨by simp [cat,byte]; omega, rfl, ?_⟩
    intro fuel le
    simp only [text, rest_cat (b := 34) (by decide), characters_read _ valid _ le, String.ofList_toList]
  · contradiction

private def many {α : Type} (one : Bytes → α × Bytes) (last : Nat) :
    Nat → Bytes → List α × Bytes
  | 0, s => ([],s)
  | k+1, s =>
    if first s = last then ([],rest s)
    else
      let (item,r) := one s
      if first r = 44 then
        let (items,z) := many one last k (rest r)
        (item :: items, z)
      else ([item],rest r)

-- A value cannot start with a closing delimiter. On success it leaves
-- the complete suffix intact. The first byte of that suffix must not be
-- a digit, since an unterminated integer could consume it.
private def reads {α : Type} (reader : Nat → Bytes → α × Bytes) (x : α) (b : Bytes) : Prop :=
  0 < b.1 ∧ (∀ r, first (cat b r) ≠ 93 ∧ first (cat b r) ≠ 125) ∧
  ∃ bound, ∀ n, bound ≤ n → ∀ r, isDigit r = false → reader n (cat b r) = (x,r)

private theorem many_read {α : Type} (last : Nat) (ends : last = 93 ∨ last = 125)
    {reader : Nat → Bytes → α × Bytes} {write : α → Option Bytes}
    (one : ∀ x b, write x = some b → reads reader x b)
    {xs : List α} {bs : List Bytes} (ok : xs.mapM write = some bs) :
    (xs ≠ [] → 0 < (contents bs).1) ∧
    ∃ bound, ∀ n, bound ≤ n → ∀ fuel, bound ≤ fuel → ∀ r,
      many (reader n) last fuel (cat (contents bs) (cat (byte last) r)) = (xs,r) := by
  have lt : last < 256 := by omega
  induction xs generalizing bs with
  | nil =>
    cases ok
    refine ⟨by simp, 1, ?_⟩
    intro n _ fuel le r
    cases fuel with
    | zero => omega
    | succ k =>
      change many _ _ _ (cat (0,0) _) = _
      rw [zero_cat, many, first_cat lt, if_pos rfl, rest_cat lt]
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b, hx, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, hxs, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨positive, starts, i, read⟩ := one x b hx
    obtain ⟨positiveTail, j, loop⟩ := ih hxs
    have ne (s : Bytes) : first (cat b s) ≠ last := by
      rcases ends with rfl | rfl
      · exact (starts s).1
      · exact (starts s).2
    refine ⟨fun _ => Nat.lt_of_lt_of_le positive (Nat.le_add_right _ _), max i j + 1, ?_⟩
    intro n le fuel enough r
    cases fuel with
    | zero => omega
    | succ fuel =>
      change many _ _ _ (cat (cat b (if (contents tail).1 == 0 then contents tail
          else cat (byte 44) (contents tail))) _) = _
      rw [assoc, many, if_neg (ne _)]
      by_cases empty : xs = []
      · subst xs
        cases hxs
        simp only [List.reverse_nil]
        have stop : isDigit (cat (byte last) r) = false := by
          simp only [isDigit, first_cat lt]
          rcases ends with rfl | rfl <;> decide
        rw [if_pos (show ((contents []).1 == 0) = true by rfl), show contents [] = (0,0) by rfl, zero_cat,
          read n (by omega) _ stop]
        simp only [first_cat lt, if_neg (show last ≠ 44 by omega), rest_cat lt]
      · have pos := positiveTail empty
        have no : ((contents tail).1 == 0) ≠ true := by simp; omega
        rw [if_neg no, assoc, read n (by omega) _ (by
          simp [isDigit, first_cat (b := 44) (by decide)])]
        simp only [first_cat (b := 44) (by decide), if_true, rest_cat (b := 44) (by decide),
          loop n (by omega) fuel (by omega) r]

-- The left inverse need only skip a colon on a known field. Field order
-- and every spelling are preserved, even if a key occurs more than once.
private def named (read : Bytes → J × Bytes) (fuel : Nat) (s : Bytes) :
    (String × J) × Bytes :=
  let (name,t) := text fuel s
  let (value,r) := read (rest t)
  ((name,value),r)

-- The leading character selects the constructor. The fixed lengths of
-- null, true and false are justified by reads_encode below.
private def unpack : Nat → Bytes → J × Bytes
  | 0, s => (.nil,s)
  | k+1, s =>
    if first s = 34 then (text k s).map J.str id
    else if first s = 91 then (many (unpack k) 93 k (rest s)).map J.arr id
    else if first s = 123 then (many (named (unpack k) k) 125 k (rest s)).map J.obj id
    else if first s = 110 then (.nil, rest (rest (rest (rest s))))
    else if first s = 116 then (.bool true, rest (rest (rest (rest s))))
    else if first s = 102 then (.bool false, rest (rest (rest (rest (rest s)))))
    else (number k s 0).map J.nat id

private theorem named_read {depth : Nat}
    (ih : ∀ j b, encode depth j = some b → reads unpack j b)
    (field : String × J) (b : Bytes)
    (ok : (do return cat (← quoted field.1) (cat (byte 58) (← encode depth field.2))) = some b) :
    reads (fun n => named (unpack n) n) field b := by
  obtain ⟨name,value⟩ := field
  obtain ⟨key, hk, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨child, hv, eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  change quoted name = some key at hk
  obtain ⟨_, _, bound, read⟩ := ih value child hv
  refine ⟨Nat.lt_of_lt_of_le (quoted_read hk (0,0)).1 (Nat.le_add_right _ _),
    ?_, max (name.toList.length + 1) bound, ?_⟩
  · intro r
    rw [assoc, (quoted_read hk _).2.1]
    decide
  · intro fuel le r sep
    simp only [assoc, named, (quoted_read hk _).2.2 fuel (by omega),
      rest_cat (b := 58) (by decide), read fuel (by omega) r sep]

private theorem reads_encode (depth : Nat) : ∀ j b, encode depth j = some b → reads unpack j b := by
  induction depth with
  | zero => intro j b eq; contradiction
  | succ k ih =>
    intro j b ok
    cases j with
    | nil | bool =>
      try rename_i flag; cases flag
      all_goals
        cases ok
        first
        | rw [show ((4, 0x6c6c756e) : Bytes) = cat (byte 110)
            (cat (byte 117) (cat (byte 108) (byte 108))) by decide]
        | rw [show ((4, 0x65757274) : Bytes) = cat (byte 116)
            (cat (byte 114) (cat (byte 117) (byte 101))) by decide]
        | rw [show ((5, 0x65736c6166) : Bytes) = cat (byte 102)
            (cat (byte 97) (cat (byte 108) (cat (byte 115) (byte 101)))) by decide]
        refine ⟨by decide, fun r => ?_, 1, ?_⟩
        · rw [assoc, first_cat (by decide)]
          decide
        intro fuel le r _
        cases fuel with
        | zero => omega
        | succ fuel =>
          simp (disch := decide) [assoc, first_cat, rest_cat, unpack]
    | nat n =>
      change decimal 20 n = some b at ok
      obtain ⟨pos, starts⟩ := number_start ok
      refine ⟨pos, fun r => ?_, b.1 + 1, ?_⟩
      · specialize starts r
        omega
      intro fuel le r sep
      obtain ⟨fuel, rfl⟩ := Nat.exists_eq_add_of_le le
      rw [show b.1 + 1 + fuel = (fuel + b.1) + 1 by omega, unpack]
      specialize starts r
      repeat rw [if_neg (by omega)]
      rw [number_read ok]
      cases fuel <;> simp [number, sep]
    | str s =>
      change quoted s = some b at ok
      refine ⟨(quoted_read ok (0,0)).1, fun r => ?_, s.toList.length + 2, ?_⟩
      · rw [(quoted_read ok r).2.1]
        decide
      intro fuel le r _
      cases fuel with
      | zero => omega
      | succ k =>
        rw [unpack, if_pos (quoted_read ok r).2.1, (quoted_read ok r).2.2 _ (by omega)]
        rfl
    | arr xs =>
      simp only [encode] at ok
      obtain ⟨bs, encoded, eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      obtain ⟨bound, decode⟩ := (many_read 93 (Or.inl rfl) ih encoded).2
      change reads _ _ (cat (byte 91) (cat (contents bs) (byte 93)))
      refine ⟨by simp [cat,byte]; omega, fun r => ?_, bound + 1, ?_⟩
      · rw [assoc, first_cat (by decide)]
        decide
      intro fuel le r _
      cases fuel with
      | zero => omega
      | succ fuel =>
        simp [assoc, unpack, first_cat (b := 91) (by decide), rest_cat (b := 91) (by decide),
          decode fuel (by omega) fuel (by omega) r]
    | obj xs =>
      simp only [encode] at ok
      obtain ⟨bs, encoded, eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      obtain ⟨bound, decode⟩ := (many_read 125 (Or.inr rfl) (named_read ih) encoded).2
      change reads _ _ (cat (byte 123) (cat (contents bs) (byte 125)))
      refine ⟨by simp [cat,byte]; omega, fun r => ?_, bound + 1, ?_⟩
      · rw [assoc, first_cat (by decide)]
        decide
      intro fuel le r _
      cases fuel with
      | zero => omega
      | succ fuel =>
        simp [assoc, unpack, first_cat (b := 123) (by decide), rest_cat (b := 123) (by decide),
          decode fuel (by omega) fuel (by omega) r]

-- Complete recovery uses as much fuel as the particular tree requires.
-- Once that budget is reached the result is independent of the budget.
private theorem recover {x : J} {m : Nat} {b : Bytes} (ok : encode m x = some b) :
    ∃ bound, ∀ n, bound ≤ n → unpack n b = (x,(0,0)) := by
  obtain ⟨k, hx⟩ := (reads_encode _ _ _ ok).2.2
  exact ⟨k, fun n le => by simpa only [cat_zero] using hx n le (0,0) (by decide)⟩

theorem encode_injective {x y : J} {m n : Nat} {b : Bytes}
    (left : encode m x = some b) (right : encode n y = some b) : x = y := by
  obtain ⟨k, hx⟩ := recover left
  obtain ⟨l, hy⟩ := recover right
  exact (Prod.mk.inj ((hx (max k l) (by omega)).symm.trans (hy (max k l) (by omega)))).1

-- The quantification over depth also allows an independent witness
-- producer to use a different bound from the release proof.
def Projected {α : Type} (b : Bytes) (decode : J → Option α) (p : α) : Prop :=
  ∃ depth tree, encode depth tree = some b ∧ decode tree = some p

theorem Projected.unique {α : Type} {b : Bytes} {decode : J → Option α} {p q : α}
    (a : Projected b decode p) (c : Projected b decode q) : p = q := by
  obtain ⟨_, _, ha, hp⟩ := a
  obtain ⟨_, _, hc, hq⟩ := c
  cases encode_injective ha hc
  exact Option.some.inj (hp.symm.trans hq)

end Windows.CoreBytes
