import Instructions
import Generator

/-! Executable 0.2 Switch. Input typing, nominal enum identities and integer
literal decoding are provided by validation. A guard observes the incoming
frame without modifying it. Only the selected transition consumes the
operand and installs bindings. -/
namespace Makoto.S1.Switch

inductive Pattern where
  | some (dst : Option Nat)
  | none
  | variant (tag : Nat)
  | int (n : Int)
  | bool (b : Bool)
  | wildcard
  | bind (tag : Nat) (dst : List (Option Nat))

def acceptsPattern : Pattern → Value → Bool
  | .some _, .optional (some _) | .none, .optional none => true
  | .variant i, .variant _ j _ => i == j
  | .int i, .scalar (.num _ j) => i == j
  | .bool b, .scalar (.flag c) => b == c
  | .wildcard, _ => true
  | .bind i _, v => v.tag == some i
  | _, _ => false

def targets : Pattern → List (Option Nat)
  | .some dst => [dst]
  | .bind _ ds => ds
  | _ => [none]

-- Non-binding arms discard the whole scrutinee. Bind and Some drop
-- only unbound fields, so a task handle must get a destination.
def fields : Pattern → Value → List Value
  | .bind _ _, .variant _ _ xs => xs
  | .bind _ _, .optional none => []
  | .bind _ _, .optional (some v) | .some _, .optional (some v) => [v]
  | _, v => [v]

-- Re-entering a loop may overwrite a stale Copy value in a binder.
private def available (s : Frame) (i : Nat) : Bool :=
  match s i with
  | none => true
  | some old => old.allowed .copy

def bindFields (s : Frame) : List (Option Nat) → List Value → Option Frame
  | [], [] => some s
  | none :: ds, x :: xs => if x.allowed .release then bindFields s ds xs else none
  | some i :: ds, x :: xs =>
    if some i ∈ ds ∨ available s i = false then none
    else (bindFields s ds xs).map (fun t => setSlot t i (some x))
  | _, _ => none

theorem unbound {s t : Frame} {ds : List (Option Nat)} {xs : List Value} {i : Nat}
    (step : bindFields s ds xs = some t) (absent : some i ∉ ds) : t i = s i := by
  induction ds generalizing xs t with
  | nil => cases xs <;> simp [bindFields] at step; rw [← step]
  | cons d ds ih =>
    cases xs with
    | nil => simp [bindFields] at step
    | cons x xs =>
      simp only [List.mem_cons, not_or] at absent
      cases d with
      | none =>
        rw [bindFields] at step
        split at step
        · exact ih step absent.2
        · contradiction
      | some j =>
        rw [bindFields] at step
        split at step
        · contradiction
        · obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp step
          exact (slot_frame u (some x) (fun eq => absent.1 (congrArg some eq))).trans
            (ih h absent.2)

/-- A successful arm initializes exactly the specified payload field,
including after skipped fields and for nested, non-Copy values. -/
theorem bound {s t : Frame} {ds : List (Option Nat)} {xs : List Value} {i : Nat} {v : Value}
    (step : bindFields s ds xs = some t) {n : Nat}
    (dst : ds[n]? = some (some i)) (src : xs[n]? = some v) : t i = some v := by
  induction ds generalizing xs t n with
  | nil => simp at dst
  | cons d ds ih =>
    cases xs with
    | nil => simp at src
    | cons x xs =>
      cases d with
      | none =>
        rw [bindFields] at step
        split at step
        · cases n with
          | zero => simp at dst
          | succ n => exact ih step (n := n) (by simpa using dst) (by simpa using src)
        · contradiction
      | some j =>
        rw [bindFields] at step
        split at step
        · contradiction
        · rename_i valid
          obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp step
          cases n with
          | zero =>
            simp at dst src
            subst j x
            exact if_pos rfl
          | succ n =>
            have atDst : ds[n]? = some (some i) := by simpa using dst
            have ne : i ≠ j := by
              rintro rfl
              exact valid (.inl (List.mem_of_getElem? atDst))
            exact (slot_frame u (some x) ne).trans
              (ih h atDst (by simpa using src))

def install (o : Operand) (pat : Pattern) (v : Value) (s : Frame) : Option Frame :=
  match o with
  | .move i => if some i ∈ targets pat then none else bindFields s (targets pat) (fields pat v)
  | _ => bindFields s (targets pat) (fields pat v)

theorem consumes {s t u : Frame} {v : Value} {i : Nat} {pat : Pattern}
    (read : operand s (.move i) = some (v,t))
    (step : install (.move i) pat v t = some u) : u i = none := by
  rw [install] at step
  split at step
  · contradiction
  · exact (unbound step ‹_›).trans (move_consumes read).1

structure Arm where
  pat : Pattern
  body : Code Frame Value

def first (v : Value) (arms : List Arm) :=
  arms.find? fun a => acceptsPattern a.pat v

theorem first_iff (v : Value) (arms : List Arm) (a : Arm) :
    first v arms = some a ↔ acceptsPattern a.pat v = true ∧
      ∃ before after, arms = before ++ a :: after ∧
        ∀ b ∈ before, acceptsPattern b.pat v = false := by
  simp [first, List.find?_eq_some_iff_append]

/-- The branch facts used by a binding pattern in ch. 04 §9.3. -/
theorem binding {arms : List Arm} {o : Operand} {k n i : Nat} {ds : List (Option Nat)}
    {body : Code Frame Value} {v x : Value} {t u : Frame}
    (chosen : first v arms = some ⟨.bind k ds, body⟩)
    (step : install o (.bind k ds) v t = some u)
    (dst : ds[n]? = some (some i)) (src : (fields (.bind k ds) v)[n]? = some x) :
    v.tag = some k ∧ u i = some x := by
  constructor
  · simpa [acceptsPattern] using ((first_iff _ _ _).mp chosen).1
  · refine bound (s := t) ?_ dst src
    cases o with
    | move j =>
      rw [install] at step
      split at step
      · contradiction
      · exact step
    | _ => exact step

private def test (o : Operand) (pat : Pattern) (s : Frame) : Bool :=
  match operand s o with
  | none => false
  | some (v,_) => acceptsPattern pat v

private def enter (loc : Site) (o : Operand) (pat : Pattern) (s : Frame) : Except Fault Frame :=
  match (operand s o).bind (fun (v,t) => install o pat v t) with
  | some u => .ok u
  | none => .error (loc.fault "invalid-frame")

def lower (loc : Site) (o : Operand) (arms : List Arm) : Code Frame Value :=
  .switch (loc.fault "unreachable") (arms.map fun a =>
    (test o a.pat, .seq (.act (.checked (enter loc o a.pat))) a.body))

variable (p : Program Frame Value) (caller : Nat × Frame)
    (loc : Site) (o : Operand) (Q : Post Frame Value) (s : Frame)

private theorem invalid (arms : List Arm) (bad : operand s o = none) :
    ¬ wp p caller (lower loc o arms) Q s := by
  induction arms with
  | nil => simp [lower, Code.switch, wp]
  | cons a rest ih =>
    simp only [lower, List.map_cons, Code.switch, wp] at *
    exact fun h => ih (h.2 (by simp [test, bad]))

private theorem selected (arms : List Arm) {v : Value} {t : Frame}
    (read : operand s o = some (v,t)) :
    wp p caller (lower loc o arms) Q s ↔
      ∃ a u, first v arms = some a ∧ install o a.pat v t = some u ∧ wp p caller a.body Q u := by
  induction arms with
  | nil => simp [lower, Code.switch, wp, first]
  | cons a rest ih =>
    change wp p caller (.branch (test o a.pat)
      (.seq (.act (.checked (enter loc o a.pat))) a.body) (lower loc o rest)) Q s ↔ _
    rw [wp, wp, wp_checked, ih]
    cases hit : acceptsPattern a.pat v with
    | false => simp [test, read, hit, first]
    | true =>
      simp only [test, read, hit, first, List.find?_cons, enter, Option.bind_some]
      cases step : install o a.pat v t <;> simp [step, thenPost]

/-- The branch rule requires a successful read, a first match and a
successful binding. A failed binding cannot fall through to a wildcard. -/
theorem wp_switch (arms : List Arm) :
    wp p caller (lower loc o arms) Q s ↔
      ∃ v t a u, operand s o = some (v,t) ∧ first v arms = some a ∧
        install o a.pat v t = some u ∧ wp p caller a.body Q u := by
  cases read : operand s o with
  | none => simp [invalid p caller loc o Q s arms read]
  | some pair =>
    obtain ⟨v,t⟩ := pair
    rw [selected p caller loc o Q s arms read]
    simp [and_assoc]

theorem forward_switch (arms : List Arm) :
    Forward.establishes (Forward.emit p caller (lower loc o arms)) Q s ↔
      ∃ v t a u, operand s o = some (v,t) ∧ first v arms = some a ∧
        install o a.pat v t = some u ∧ Forward.establishes (Forward.emit p caller a.body) Q u := by
  simp only [Forward.exact_wp, wp_switch]

-- A missed non-exhaustive switch cannot satisfy even a trivial postcondition.
example : ¬ wp p caller (lower loc (.const (.scalar (.flag true)))
    [⟨.bool false, .skip⟩]) (fun _ _ => True) s := by
  rw [wp_switch]
  simp [operand, Value.literal, first, acceptsPattern]

example : first (.num .i64 (-1))
    [⟨.int 0, .skip⟩, ⟨.int (-1), .brk 2⟩, ⟨.wildcard, .skip⟩] =
    some ⟨.int (-1), .brk 2⟩ := by rfl

example : acceptsPattern (.variant 1) (.optional (some .unit)) = false := by rfl

example : first (.optional none) [⟨.some none, .skip⟩, ⟨.none, .cont 0⟩] =
    some ⟨.none, .cont 0⟩ := by rfl

example : bindFields (fun _ => none) [none] [.task 9] = none := by rfl

example : bindFields (fun _ => none) [some 2, some 2] [.unit, .unit] = none := by rfl

example : install (.move 0) (.bind 1 [none, some 2])
    (.variant 3 1 [.box .unit, .task 8]) (fun _ => none) =
    some (setSlot (fun _ => none) 2 (some (.task 8))) := by rfl

example : install (.move 0) (.bind 1 [some 0]) (.optional (some (.box .unit)))
    (fun _ => none) = none := by rfl

private def incoming (v : Value) : Frame :=
  setSlot (fun _ => none) 0 (some (.variant 3 1 [.box .unit, v]))

private def route (ds : List (Option Nat)) : List Arm :=
  [⟨.variant 0, .abort (loc.fault "unreachable")⟩, ⟨.bind 1 ds, .skip⟩, ⟨.wildcard, .skip⟩]

theorem move_route :
    Forward.establishes (Forward.emit p caller (lower loc (.move 0)
      (route loc [none, some 2]))) (fun u _ => u 0 = none ∧ u 2 = some (.task 8))
        (incoming (.task 8)) := by
  rw [forward_switch]
  let cleared := setSlot (incoming (.task 8)) 0 none
  refine ⟨.variant 3 1 [.box .unit, .task 8], cleared,
    ⟨.bind 1 [none, some 2], .skip⟩, setSlot cleared 2 (some (.task 8)),
    rfl, rfl, rfl, ?_⟩
  rw [Forward.exact_wp, wp]
  exact ⟨rfl,rfl⟩

-- With a releasable payload the wildcard alone succeeds. Adding a matching
-- arm with a short binder list must reject the switch before its body.
example : Forward.establishes (Forward.emit p caller (lower loc (.move 0)
    [⟨.wildcard, .skip⟩])) (fun _ _ => True) (incoming .unit) := by
  rw [forward_switch]
  let cleared := setSlot (incoming .unit) 0 none
  refine ⟨.variant 3 1 [.box .unit, .unit], cleared, ⟨.wildcard, .skip⟩, cleared, rfl, rfl, rfl, ?_⟩
  rw [Forward.exact_wp, wp]
  trivial

theorem malformed_rejected :
    ¬ Forward.establishes (Forward.emit p caller (lower loc (.move 0)
      (route loc [some 2]))) (fun _ _ => True) (incoming .unit) := by
  rw [forward_switch]
  rintro ⟨v,t,a,u,h,e,b,_⟩
  change some (.variant 3 1 [.box .unit, .unit], setSlot (incoming .unit) 0 none) = some (v,t) at h
  cases h
  change some (Arm.mk (.bind 1 [some 2]) .skip) = some a at e
  cases e
  change none = some u at b
  contradiction

end Makoto.S1.Switch
