import LocalProcess
import LocalTransport

/-!
A journal entry puts the output tag immediately before the line. With
the little-endian representation this adds the low byte to the packed
line. Consume the exact next line of the named file. The check succeeds
only when the schedule, journal and all five files end together.
-/
namespace NativeProof.LocalOutputTrace
open LocalProcess (Files)

def empty : Files := ⟨[], [], [], [], []⟩

private def push (d x : Nat) (f : Files) : Files :=
  match d with
  | 65 => { f with arena := x :: f.arena }
  | 80 => { f with search := x :: f.search }
  | 82 => { f with reply := x :: f.reply }
  | 84 => { f with shared := x :: f.shared }
  | 76 => { f with lookup := x :: f.lookup }
  | _ => f

def project (js : List Nat) : Files :=
  js.foldr (fun n => push (n % 256) (n / 256)) empty

private def pop (d : Nat) (f : Files) : Option (Nat × Files) :=
  match d with
  | 65 => f.arena.head?.map fun x => (x, { f with arena := f.arena.tail })
  | 80 => f.search.head?.map fun x => (x, { f with search := f.search.tail })
  | 82 => f.reply.head?.map fun x => (x, { f with reply := f.reply.tail })
  | 84 => f.shared.head?.map fun x => (x, { f with shared := f.shared.tail })
  | 76 => f.lookup.head?.map fun x => (x, { f with lookup := f.lookup.tail })
  | _ => none

private theorem restore {d x : Nat} {f rest : Files} (ok : pop d f = some (x,rest)) :
    d < 256 ∧ push d x rest = f := by
  cases f with
  | mk a b c e l =>
    cases rest
    unfold pop at ok
    split at ok
    · cases a <;> simp_all [push]
    · cases b <;> simp_all [push]
    · cases c <;> simp_all [push]
    · cases e <;> simp_all [push]
    · cases l <;> simp_all [push]
    · contradiction

private def finished (f : Files) :=
  f.arena.isEmpty && f.search.isEmpty && f.reply.isEmpty &&
  f.shared.isEmpty && f.lookup.isEmpty

def check : List Nat → List Nat → Files → Bool
  | [], [], f => finished f
  | d :: ds, n :: ns, f =>
    match pop d f with
    | some (x,rest) => n == d + 256*x && check ds ns rest
    | none => false
  | _, _, _ => false

variable {ds js : List Nat} {f : Files}

theorem exactLines (ok : check ds js f = true) :
    js.map (· % 256) = ds ∧ project js = f := by
  induction ds generalizing js f with
  | nil =>
    cases js with
    | nil =>
      cases f
      simp [check, finished] at ok
      simp [project, empty, *]
    | cons => contradiction
  | cons d ds ih =>
    cases js with
    | nil => contradiction
    | cons n ns =>
      rw [check] at ok
      split at ok
      · rename_i x rest got
        obtain ⟨bound, back⟩ := restore got
        obtain ⟨eq, tail⟩ := Bool.and_eq_true_iff.mp ok
        have hn := eq_of_beq eq
        obtain ⟨channels, lines⟩ := ih tail
        have low : n % 256 = d := by omega
        have high : n / 256 = x := by omega
        exact ⟨by simp [low, channels], by
          change push (n % 256) (n / 256) (project ns) = _
          rw [low, high, lines, back]⟩
      · contradiction

theorem unique (ok : check ds js f = true) {other : List Nat} (also : check ds other f = true) :
    other = js := by
  induction ds generalizing js other f with
  | nil =>
    cases js <;> cases other <;> first | rfl | contradiction
  | cons d ds ih =>
    cases js with
    | nil => contradiction
    | cons n ns =>
      cases other with
      | nil => contradiction
      | cons m ms =>
        rw [check] at ok also
        split at ok
        · rename_i x rest got
          rw [got] at also
          obtain ⟨a, first⟩ := Bool.and_eq_true_iff.mp ok
          obtain ⟨b, second⟩ := Bool.and_eq_true_iff.mp also
          rw [ih first second, eq_of_beq a, eq_of_beq b]
        · contradiction

theorem uniqueBytes {xs ys : List Nat} (first : ∀ b ∈ xs, b < 256) (second : ∀ b ∈ ys, b < 256)
    (ok : check ds (LocalTransport.codes xs) f = true)
    (also : check ds (LocalTransport.codes ys) f = true) : xs = ys :=
  (LocalTransport.injective first second).mp (unique also ok)

theorem controls :
    let f : Files := ⟨[1], [], [2], [], []⟩
    check [82,65] [594,321] f = true ∧
    project [594,321] = project [321,594] ∧
    check [82,65] [321,594] f = false ∧
    check [82,65] [594] f = false ∧
    check [82] [594] f = false ∧
    check [82,65] [594,321,321] f = false ∧
    check [82,65] [594,577] f = false ∧
    check [255] [511] empty = false := by
  refine ⟨rfl, rfl, ?_⟩
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``exactLines
  checkNativeProofAxioms ``unique
  checkNativeProofAxioms ``uniqueBytes
  checkNativeProofAxioms ``controls

end NativeProof.LocalOutputTrace
