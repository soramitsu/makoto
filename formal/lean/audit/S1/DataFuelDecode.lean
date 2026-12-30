import DataFuelParser
import DataBytes

/-! The full byte length suffices whenever any reader allowance
    accepts. The result covers parsing, exact byte reconstruction
    and projection through Schema.decode. -/
namespace Makoto.S1.Raw
open NativeProof Windows Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {bytes : List UInt8} {k n : Nat} {p : Program} {tree : CoreJson.J}

theorem jsonFuel (hit : jsonAt k bytes = some tree) (enough : k ≤ n ∨ bytes.length ≤ n) :
    jsonAt n bytes = some tree ∧ CoreBytes.encode n tree = CoreBytes.encode k tree := by
  let cs := bytes.map fun b => Char.ofNat b.toNat
  have read : CoreJson.read k cs = some (tree,[]) := by
    simp only [jsonAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at hit
    obtain ⟨v,rest,found,last⟩ := hit
    cases rest with
    | nil => cases Option.some.inj last; exact found
    | cons => contradiction
  have bounds := (Fuel.parser k).1 read
  obtain ⟨again,stable⟩ := bounds.2 n (by simpa [cs] using enough)
  have before := (bounds.2 k (.inl (Nat.le_refl _))).2
  refine ⟨?_,Fuel.same stable before⟩
  simp only [jsonAt,cs] at again ⊢
  rw [again]
  rfl

theorem decodeFuel (hit : decodeAt k bytes = some p) (enough : k ≤ n ∨ bytes.length ≤ n) :
    decodeAt n bytes = some p := by
  simp only [decodeAt,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit ⊢
  obtain ⟨v,parsed,u,written,program⟩ := hit
  obtain ⟨again,same⟩ := jsonFuel parsed enough
  exact ⟨v,again,u,by rw [same];exact written,program⟩

theorem decodeLength (enough : bytes.length ≤ n) :
    decodeAt n bytes = some p ↔ ∃ k, decodeAt k bytes = some p :=
  ⟨fun ok => ⟨n,ok⟩,fun ⟨_,ok⟩ => decodeFuel ok (.inr enough)⟩

theorem decodeAll_iff : decodeAll bytes = some p ↔ ∃ k, decodeAt k bytes = some p :=
  decodeLength (Nat.le_succ _)

theorem decodeStable (enough : bytes.length ≤ n) : decodeAt n bytes = decodeAll bytes := by
  cases a : decodeAt n bytes with
  | some q => exact (decodeAll_iff.mpr ⟨n,a⟩).symm
  | none =>
    cases b : decodeAll bytes with
    | none => rfl
    | some q =>
      have hit := (decodeLength enough).mpr (decodeAll_iff.mp b)
      rw [a] at hit
      contradiction

theorem refusedAll : decodeAll bytes = none ↔ ∀ k, decodeAt k bytes = none := by
  constructor
  · intro none k
    cases a : decodeAt k bytes with
    | none => rfl
    | some q =>
      have hit := decodeAll_iff.mpr ⟨k,a⟩
      rw [none] at hit
      contradiction
  exact fun no => no _

theorem fixedShort (short : bytes.length ≤ 256) : decode bytes = decodeAll bytes :=
  decodeAtFixed ▸ decodeStable short

#print axioms jsonFuel
#print axioms decodeFuel
#print axioms decodeLength
#print axioms decodeAll_iff
#print axioms decodeStable
#print axioms refusedAll
#print axioms fixedShort
end Makoto.S1.Raw
