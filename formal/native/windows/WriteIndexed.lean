/- Replay each exact successor list using bounded indices into the frame table. -/
import WriteGraph

namespace Windows

def norm (f : Nat → Option Insn) : Nat → Option Insn
  | 0 => f 0
  | n+1 => f (n+1)

theorem norm_eq (f : Nat → Option Insn) : norm f = f := by
  funext n
  cases n <;> rfl

def normalized (p : Image) := {p with code := norm p.code}

theorem normalized_eq (p : Image) : normalized p = p := by
  simp [normalized, norm_eq]

theorem normalizeFile (file : Option Image) : file.map normalized = file := by
  cases file <;> simp [normalized_eq]

def frameRange (get : Nat → WriteFrame) (start size : Nat) :=
  (List.range' start size).map get

def checkRange (file : Option Image) (get : Nat → WriteFrame) (size start : Nat) :
    List (List Nat) → Bool
  | [] => file.isSome
  | cs :: rest =>
    cs.all (fun i => decide (i < size)) &&
    decide ((file.bind fun p => writeNext p (get start)) = some (cs.map get)) &&
    checkRange file get size (start+1) rest

theorem checkedRange {file : Option Image} {get : Nat → WriteFrame} {size start : Nat}
    {rows : List (List Nat)} (ok : checkRange file get size start rows = true) :
    framePart file (frameRange get 0 size) (frameRange get start rows.length) = true := by
  cases file with
  | none => cases rows <;> simp [checkRange] at ok
  | some p =>
    induction rows generalizing start with
    | nil => simp [framePart, frameRange]
    | cons cs rest ih =>
      rw [checkRange, Bool.and_eq_true, Bool.and_eq_true] at ok
      obtain ⟨⟨bounds, next⟩, tail⟩ := ok
      have eq : writeNext p (get start) = some (cs.map get) := of_decide_eq_true next
      have valid : frameOk p (frameRange get 0 size) (get start) = true := by
        rw [frameOk, eq, Option.any_some]
        apply List.all_eq_true.mpr
        intro f mem
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
        have lt := of_decide_eq_true (List.all_eq_true.mp bounds i hi)
        exact decide_eq_true (List.mem_map.mpr ⟨i, by simpa using lt, rfl⟩)
      change (frameRange get start (cs :: rest).length).all (frameOk p (frameRange get 0 size)) = true
      rw [List.length_cons, frameRange, List.range'_succ, List.map_cons, List.all_cons,
        valid, Bool.true_and]
      exact ih tail

theorem joinRange {file : Option Image} {frames : List WriteFrame} {get : Nat → WriteFrame}
    {start n m : Nat} (h : framePart file frames (frameRange get start n) = true)
    (k : framePart file frames (frameRange get (start+n) m) = true) :
    framePart file frames (frameRange get start (n+m)) = true := by
  rw [frameRange, ← List.range'_append_1, List.map_append]
  exact joinParts h k

end Windows
