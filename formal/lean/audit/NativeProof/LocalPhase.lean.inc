import LocalPredicateOrder
import LocalTimeline

/-!
The observer also writes the lookup tags into the shared file. A
position counts earlier non-lookup markers within the call. This
retains information lost when the two logs are read independently.
-/
namespace NativeProof.LocalPhase
open LocalPredicateOrder (Tag Item line stream tags)
open LocalTimeline (Mark Line)

abbrev Label := Nat × Nat
abbrev Wire := List (Sum Label Mark)
abbrev Phase := List (Nat × Label)
abbrev Rows := List Phase

def tag : Item → Nat
  | .ordinary .query => 'Q'.toNat
  | .ordinary .hash => 'H'.toNat
  | .ordinary .bucket => 'B'.toNat
  | .ordinary .key => 'K'.toNat
  | .ordinary .compare => 'C'.toNat
  | .ordinary .exit => 'E'.toNat
  | .test _ => 'P'.toNat

def expected : Rows :=
  (LocalCaller.plan.zip LocalPlan.plan).zipIdx.map fun ((o,r),i) =>
    (line (i+1) r.start o).map fun p => (0,r.start,tag p)

def clean (p : Phase) := p.all fun x => x.1 == 0

def slots (n : Nat) : Wire → Phase
  | [] => []
  | .inl e :: rest => (n,e) :: slots n rest
  | .inr _ :: rest => slots (n+1) rest

def events : Wire → Line
  | [] => []
  | .inl _ :: rest => events rest
  | .inr e :: rest => e :: events rest

def join (ps : Phase) (ms : Line) : Wire :=
  ps.map (fun p => .inl p.2) ++ ms.map Sum.inr

-- Once any shared marker has occurred, a clean trace cannot have
-- another lookup tag. No assumption about clock monotonicity is needed.
private theorem later (xs : Wire) (n : Nat) (ok : clean (slots (n+1) xs) = true) :
    slots (n+1) xs = [] ∧ xs = (events xs).map Sum.inr := by
  induction xs generalizing n with
  | nil => exact ⟨rfl,rfl⟩
  | cons m ms ih =>
    cases m with
    | inl e => simp [slots, clean] at ok
    | inr e =>
      obtain ⟨nil,eq⟩ := ih (n+1) ok
      exact ⟨nil,congrArg (Sum.inr e :: ·) eq⟩

theorem before (xs : Wire) (ok : clean (slots 0 xs) = true) :
    xs = join (slots 0 xs) (events xs) := by
  induction xs with
  | nil => rfl
  | cons m ms ih =>
    cases m with
    | inl e =>
      have rest : clean (slots 0 ms) = true := by simpa [clean, slots] using ok
      exact congrArg (Sum.inl e :: ·) (ih rest)
    | inr e =>
      obtain ⟨nil,eq⟩ := later ms 0 ok
      rw [slots, nil]
      exact congrArg (Sum.inr e :: ·) eq

def ordinary (x : Nat × Label) : Option Tag :=
  match x.2.2 with
  | 81 => some .query
  | 72 => some .hash
  | 66 => some .bucket
  | 75 => some .key
  | 67 => some .compare
  | 69 => some .exit
  | _ => none

theorem coverage :
    expected.length = 35 ∧ expected.flatten.length = 379 ∧
    expected.all clean = true ∧
    expected.flatten.filterMap ordinary = tags stream ∧
    expected.flatten.map (fun x => x.2.2) = stream.map tag ∧
    expected.flatten.length + LocalTimeline.schedule.flatten.length = 1523 := by
  decide +kernel

theorem order {ps : Rows} (observed : ps = expected) {i : Nat} {xs : Wire}
    (placed : ps[i]? = some (slots 0 xs)) :
    xs = join (slots 0 xs) (events xs) :=
  before xs (List.all_eq_true.mp coverage.2.2.1 _ (List.mem_of_getElem? (observed ▸ placed)))

theorem controls :
    let endLookup : Sum Label Mark := .inl (1,'E'.toNat)
    let beginCall : Sum Label Mark := .inr (1,.outer 'B'.toNat 0)
    let original := [endLookup, beginCall]
    let changed := [beginCall, endLookup]
    clean (slots 0 original) = true ∧ clean (slots 0 changed) = false ∧
    events original = events changed ∧
    (slots 0 original).map Prod.snd = (slots 0 changed).map Prod.snd := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``before
  checkNativeProofAxioms ``coverage
  checkNativeProofAxioms ``order
  checkNativeProofAxioms ``controls

end NativeProof.LocalPhase
