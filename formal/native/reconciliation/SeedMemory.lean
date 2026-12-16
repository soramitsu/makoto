import CaptureEncoding

/-!
Compose one generated row with the rest of the receipt allocation.
The six bytes of padding in each slot retain their old values, even
when the corresponding unused payloads vary between iterations.
-/
namespace NiuePay.A64.Deferred.Capture.Generator
open NiuePay.Batch ColumnMemory

def commit (m : Memory) (p : Word) (f : Nat → Byte) : Memory := fun q =>
  if p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + 154 then some (f (q.toNat - p.toNat))
  else m q

def more (u : Encoding.Unused) (fill : Encoding.Fill) : Encoding.Fill
  | 0 => u
  | k+1 => fill k

theorem commitCons {m : Memory} {p : Word} {f : Nat → Byte} {r : Receipt}
    {u : Encoding.Unused} {rs : List Receipt}
    (fit : p.toNat + (r::rs).length*160 < 2^64)
    (eq : ∀ i, i < 154 → f i = Encoding.field r u i) (fill : Encoding.Fill) :
    Encoding.write (commit m p f) (p+160) rs fill =
      Encoding.write m p (r::rs) (more u fill) := by
  rw [List.length_cons] at fit
  have next : (p+160).toNat = p.toNat + 160 := position (addr := p) (k := 160) (by omega)
  funext q
  dsimp only [Encoding.write, commit]
  rw [next]
  by_cases tail : p.toNat + 160 ≤ q.toNat
  · have shift : (q.toNat - p.toNat) / 160 = (q.toNat - (p.toNat + 160)) / 160 + 1 := by omega
    have byte : (q.toNat - p.toNat) % 160 = (q.toNat - (p.toNat + 160)) % 160 := by omega
    have miss : ¬q.toNat < p.toNat + 154 := by omega
    simp only [tail, show p.toNat ≤ q.toNat by omega, true_and, if_neg miss,
      shift, byte, List.getElem?_cons_succ, more]
  · rw [if_neg (by omega : ¬(p.toNat + 160 ≤ q.toNat ∧
          (q.toNat - (p.toNat + 160)) % 160 < 154)),
        Nat.mod_eq_of_lt (by omega : q.toNat - p.toNat < 160),
        Nat.div_eq_of_lt (by omega : q.toNat - p.toNat < 160)]
    split
    · rw [if_pos (by omega : p.toNat ≤ q.toNat ∧ q.toNat - p.toNat < 154), eq _ (by omega)]
      rfl
    · rw [if_neg (by omega : ¬(p.toNat ≤ q.toNat ∧ q.toNat - p.toNat < 154))]

theorem commitNil (m : Memory) (p : Word) (fill : Encoding.Fill) :
    Encoding.write m p [] fill = m := by
  funext q
  simp [Encoding.write]

#print axioms commitCons
#print axioms commitNil
end NiuePay.A64.Deferred.Capture.Generator
