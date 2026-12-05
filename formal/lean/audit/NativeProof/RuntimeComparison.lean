import audit.NativeProof.RuntimeWord

/-! The Rust executor compares whole typed values for equality. Numeric order
unboxes the two signed host values. The extracted checker uses unsigned words,
Boolean flags and flat u64 arrays. -/
namespace NativeProof.RuntimeWord
open CoreExec

inductive Tag where | u64 | usize deriving DecidableEq
inductive Payload where
  | flag (v : Bool)
  | number (n : Nat)
  | array (vs : List Nat)
  deriving DecidableEq

/-- The restriction of Rust's derived structural equality to runtime values
in this kernel, including the machine type of each integer in an array. -/
inductive Host where
  | flag (v : Bool)
  | number (n : Int) (t : Tag)
  | array (vs : List (Int × Tag))
  deriving DecidableEq

def host (t : Tag) : Payload → Host
  | .flag b => .flag b | .number n => .number n t
  | .array ns => .array (ns.map (fun (n : Nat) => ((n : Int), .u64)))

def lower : Payload → Val
  | .flag b => .flag b | .number n => .word n | .array ns => .words ns

private def fromHost : Host → Payload
  | .flag b => .flag b | .number n _ => .number n.toNat
  | .array ds => .array (ds.map (fun p => p.1.toNat))

private def fromVal : Val → Option Payload
  | .flag b => some (.flag b) | .word n => some (.number n)
  | .words ns => some (.array ns) | .unset => none

private theorem host_left (t : Tag) (x : Payload) : fromHost (host t x) = x := by
  cases x <;> simp [fromHost, host, List.map_map, Function.comp_def]

private theorem lower_left (x : Payload) : fromVal (lower x) = some x := by cases x <;> rfl

/-- For operands at a common word type, the executor's Eq/Ne dispatch
agrees for arbitrary Boolean flags, words and arbitrarily long word arrays. -/
theorem value_equality (t : Tag) (neg : Bool) (x y : Payload) :
    some (.flag (equalValue neg ((host t x) == (host t y)))) =
      binary (if neg then .ne else .eq) (lower x) (lower y) := by
  have hh : host t x = host t y ↔ x = y := by
    constructor
    · intro h; simpa only [host_left] using congrArg fromHost h
    · rintro rfl; rfl
  have hc : lower x = lower y ↔ x = y := by
    constructor
    · intro h; simpa only [lower_left, Option.some.injEq] using congrArg fromVal h
    · rintro rfl; rfl
  have same : (host t x == host t y) = (lower x == lower y) := by
    by_cases eq : x = y
    · subst y; simp
    · rw [beq_eq_false_iff_ne.mpr (mt hh.mp eq), beq_eq_false_iff_ne.mpr (mt hc.mp eq)]
  cases neg
  · change some (Val.flag (host t x == host t y)) = some (Val.flag (lower x == lower y))
    rw [same]
  · change some (Val.flag (!(host t x == host t y))) = some (Val.flag (!(lower x == lower y)))
    rw [same]

/-- Ge does not occur in this Core fragment. Reversing its two arguments to
Le also checks the default branch of the Rust comparison dispatcher. -/
theorem ordered_comparison (op : Relation) (a b : Nat) :
    some (Val.flag (ordered op a b)) =
      (match op with
       | .lt => binary .lt (.word a) (.word b)
       | .le => binary .le (.word a) (.word b)
       | .gt => binary .gt (.word a) (.word b)
       | .ge => binary .le (.word b) (.word a)) := by
  cases op
  all_goals change some (Val.flag _) = some (Val.flag _)
  all_goals simp [ordered]

theorem mutated_equality :
    let xs := host .u64 (.array [0, 2^64-1])
    equalValue false (xs == xs) = true ∧ mutatedEquality false (xs == xs) = false := by decide

end NativeProof.RuntimeWord
