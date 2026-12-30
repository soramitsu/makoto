import DataFuelDecode
import DataCallBytes

/-! The call theorem now needs only existence of a successful
    decode. Its conclusions hold at every fuel at least the byte
    length. The call rule, loan obligations and run budgets are
    unchanged. -/
namespace Makoto.S1.Raw.Full.Calls
open Schema Static
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

variable {bytes : List UInt8} {k n fid : Nat} {p : Program} {f : Func}
    {args : List Value} {b : Budget} {out : Good} {code : Block} {r : Rule} {needs : Needs}

theorem entryStable (enough : bytes.length ≤ k) :
    entryAt k bytes fid args b n = entryAt bytes.length bytes fid args b n := by
  simp only [entryAt,decodeStable enough,decodeStable (Nat.le_refl bytes.length)]

theorem successAtLength :
    entryAt bytes.length bytes fid args b n = .success out ↔
      ∃ fuel, entryAt fuel bytes fid args b n = .success out := by
  refine ⟨fun hit => ⟨_,hit⟩,?_⟩
  rintro ⟨fuel,hit⟩
  unfold entryAt at hit
  split at hit <;> try contradiction
  rename_i program found
  rw [entryRead (decodeFuel found (.inr (Nat.le_refl _)))]
  exact hit

theorem fromBound (read : ∃ fuel, decodeAt fuel bytes = some p)
    (enough : bytes.length ≤ k) (law : Lends r needs) (ok : accepts r p = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code)
    (good : Admissible p f args)
    (side : ∀ c m, Begins p fid args b f c m → Obliged needs p f b c (boot f fid m b)) :
    (∃ out, entryAt k bytes fid args b n = .success out ∧ Ensures p fid args b n out ∧
      Lengths p f args out) ∨
    ∃ why i ticks, entryAt k bytes fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] :=
  fromBytesAt ((decodeLength enough).mpr read) law ok index body good side

#print axioms entryStable
#print axioms successAtLength
#print axioms fromBound
end Makoto.S1.Raw.Full.Calls
