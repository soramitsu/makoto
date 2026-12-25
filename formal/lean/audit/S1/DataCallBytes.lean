import DataBytes
import DataCallPlaces

/-! Calls from package bytes of any size. The fuel `k` of the JSON reader is a
    parameter, and an answer does not depend on it. -/
namespace Makoto.S1.Raw.Full.Calls
open Schema Static
set_option autoImplicit false

variable {p : Program} {f : Func} {fid k n : Nat} {args : List Value} {b : Budget} {out : Good} {bytes : List UInt8}
variable {code : Block} {r : Rule} {needs : Needs}

/-- The run of a program that the given fuel reads from the bytes. -/
def entryAt (k : Nat) (bytes : List UInt8) (fid : Nat) (args : List Value) (b : Budget) (n : Nat) : Result :=
  match decodeAt k bytes with
  | some p => enter p fid args b n
  | none => .rejected .invalid 0 0

theorem entryFixed : entry = entryAt 256 := rfl

theorem entryRead (read : decodeAt k bytes = some p) : entryAt k bytes fid args b n = enter p fid args b n := by
  simp only [entryAt,read]

/-- `sound` for every amount of fuel. -/
theorem soundAt (ok : entryAt k bytes fid args b n = .success out) :
    ∃ p, (∀ q, Represents bytes q ↔ q = p) ∧ Ensures p fid args b n out := by
  unfold entryAt at ok
  split at ok <;> try contradiction
  rename_i p read
  exact ⟨p,uniqueAt read,ensured ok⟩

/-- `fromBytes` for every amount of fuel. -/
theorem fromBytesAt (read : decodeAt k bytes = some p) (law : Lends r needs) (ok : accepts r p = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code)
    (good : Admissible p f args) (side : ∀ c m, Begins p fid args b f c m → Obliged needs p f b c (boot f fid m b)) :
    (∃ out, entryAt k bytes fid args b n = .success out ∧ Ensures p fid args b n out ∧ Lengths p f args out) ∨
    ∃ why i ticks, entryAt k bytes fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] := by
  rw [entryRead read]
  rcases outcome (b := b) (n := n) law ok index body good side with ⟨out,done⟩ | bad
  · obtain ⟨g,c,m,begins,_⟩ := opened done
    obtain rfl : g = f := Option.some.inj (begins.2.1.symm.trans index)
    exact .inl ⟨out,done,ensured done,lengths law ok begins (side c m begins) done⟩
  · exact .inr bad

/-- Calls with value arguments. -/
theorem valuesFromBytesAt (read : decodeAt k bytes = some p) (ok : accepts values p = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code)
    (good : Admissible p f args) :
    (∃ out, entryAt k bytes fid args b n = .success out ∧ Ensures p fid args b n out ∧ Lengths p f args out) ∨
    ∃ why i ticks, entryAt k bytes fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] :=
  fromBytesAt read valuesLend ok index body good fun _ _ _ => noDuty

/-- Calls with values and loans of places and slices. The obligation is about
    every call that a run reaches. -/
theorem placesFromBytesAt (read : decodeAt k bytes = some p) (ok : accepts places p = true) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (good : Admissible p f args)
    (side : ∀ c m, Begins p fid args b f c m → Obliged Sound p f b c (boot f fid m b)) :
    (∃ out, entryAt k bytes fid args b n = .success out ∧ Ensures p fid args b n out ∧ Lengths p f args out) ∨
    ∃ why i ticks, entryAt k bytes fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] :=
  fromBytesAt read placesLend ok index body good side

/-- The same without an obligation. -/
theorem sureFromBytesAt (read : decodeAt k bytes = some p) (ok : accepts sure p = true) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (good : Admissible p f args) :
    (∃ out, entryAt k bytes fid args b n = .success out ∧ Ensures p fid args b n out ∧ Lengths p f args out) ∨
    ∃ why i ticks, entryAt k bytes fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit] :=
  fromBytesAt read sureLend ok index body good fun _ _ _ => noDuty

#print axioms soundAt
#print axioms fromBytesAt
#print axioms valuesFromBytesAt
#print axioms placesFromBytesAt
#print axioms sureFromBytesAt
end Makoto.S1.Raw.Full.Calls
