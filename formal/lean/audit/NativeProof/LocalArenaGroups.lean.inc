import LocalArenaWire

/-!
Read a whole stderr transcript back into per-call inputs. An owner line
delimits a batch, even when the call did not allocate or store anything.
Only events may follow the cleanup line. Keep each observation in order.
-/
namespace NativeProof.LocalArenaGroups
open LocalArenaWire (Item)
open LocalFrame (Field)
open ArenaTrace (Groups)
open Arena (Event)

abbrev Samples := List (List ArenaFields.Sample)
abbrev Output := Groups × List Event × Samples

def body (last : Field) (stop : List Event) : List Field → Groups → Samples → List Item
  | j :: js, es :: calls, vs :: samples =>
    .owner j :: (es.map Item.event ++ (vs.map Item.descriptor ++ body last stop js calls samples))
  | _, _, _ => .owner last :: stop.map Item.event

def file (base : Option Nat) (js : List Field) (last : Field)
    (calls : Groups) (stop : List Event) (samples : Samples) : List Item :=
  (base.map Item.base).toList ++ body last stop js calls samples

private def events : List Item → List Event × List Item
  | .event e :: xs =>
    let p := events xs
    (e :: p.1, p.2)
  | xs => ([], xs)

private def fields : List Item → List ArenaFields.Sample × List Item
  | .descriptor v :: xs =>
    let p := fields xs
    (v :: p.1, p.2)
  | xs => ([], xs)

private def batches (last : Field) : List Field → List Item → Option Output
  | [], .owner j :: xs => do
    let (es, tail) := events xs
    guard (j == last && tail.isEmpty)
    return ([], es, [])
  | h :: hs, .owner j :: xs => do
    guard (j == h)
    let (es, rest) := events xs
    let (vs, tail) := fields rest
    let (calls, stop, samples) ← batches last hs tail
    return (es :: calls, stop, vs :: samples)
  | _, _ => none

def separate (js : List Field) (last : Field) : List Item → Option (Option Nat × Output)
  | .base p :: xs => Prod.mk (some p) <$> batches last js xs
  | xs => Prod.mk none <$> batches last js xs

def read (js : List Field) (last : Field) (raw : List Nat) :=
  (LocalArenaWire.read raw).bind (separate js last)

private theorem takeEvents (es : List Event) {xs : List Item} (ok : events xs = ([], xs)) :
    events (es.map Item.event ++ xs) = (es, xs) := by
  induction es with
  | nil => exact ok
  | cons e es ih => simp only [List.map_cons, List.cons_append, events, ih]

private theorem takeFields (vs : List ArenaFields.Sample) (j : Field) (xs : List Item) :
    fields (vs.map Item.descriptor ++ .owner j :: xs) = (vs, .owner j :: xs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.map_cons, List.cons_append, fields, ih]

private theorem starts (last : Field) (stop : List Event) (js : List Field) (cs : Groups)
    (ss : Samples) : ∃ j xs, body last stop js cs ss = .owner j :: xs := by
  cases js <;> cases cs <;> cases ss <;> exact ⟨_, _, rfl⟩

private theorem restore (last : Field) (stop : List Event) {js : List Field} {cs : Groups}
    {ss : Samples} (a : cs.length = js.length) (b : ss.length = js.length) :
    batches last js (body last stop js cs ss) = some (cs, stop, ss) := by
  induction js generalizing cs ss with
  | nil =>
    have h : events (stop.map Item.event) = (stop, []) := by
      simpa using takeEvents stop (xs := []) rfl
    simp only [List.length_nil, List.length_eq_zero_iff] at a b
    subst cs ss
    simp [body, batches, h]
    rfl
  | cons j js ih =>
    cases cs with
    | nil => simp at a
    | cons es cs =>
      cases ss with
      | nil => simp at b
      | cons vs ss =>
        have back := ih (Nat.succ.inj a) (Nat.succ.inj b)
        obtain ⟨k,xs,eq⟩ := starts last stop js cs ss
        rw [eq] at back
        have skip : events (vs.map Item.descriptor ++ .owner k :: xs) =
            ([], vs.map Item.descriptor ++ .owner k :: xs) := by cases vs <;> rfl
        simp [body, eq, batches, takeEvents es skip, takeFields, back]
        rfl

theorem inverse (base : Option Nat) (last : Field) (stop : List Event) {js : List Field}
    {cs : Groups} {ss : Samples} (a : cs.length = js.length) (b : ss.length = js.length) :
    separate js last (file base js last cs stop ss) = some (base, cs, stop, ss) := by
  have h := restore last stop a b
  obtain ⟨k,xs,eq⟩ := starts last stop js cs ss
  rw [eq] at h
  cases base <;> simp [file, eq, separate, h]

theorem recover {base : Option Nat} {js : List Field} {last : Field} {cs : Groups}
    {stop : List Event} {ss : Samples} {ns : List Nat}
    (a : cs.length = js.length) (b : ss.length = js.length)
    (ok : LocalArenaWire.check ns (file base js last cs stop ss) = true) :
    read js last (LocalWire.bytes ns) = some (base, cs, stop, ss) := by
  rw [read, (LocalArenaWire.recover ok _).mpr rfl, Option.bind_some, inverse base last stop a b]

-- The reverse direction rules out a second, differently grouped transcript
-- with the same result. Each reader consumes exactly the items it returns.
private theorem eventSplit (xs : List Item) :
    ∃ es tail, events xs = (es, tail) ∧ xs = es.map Item.event ++ tail := by
  induction xs with
  | nil => exact ⟨[], [], rfl, rfl⟩
  | cons x xs ih =>
    cases x with
    | event e =>
      obtain ⟨es, tail, eq, rfl⟩ := ih
      exact ⟨e :: es, tail, by simp [events, eq], rfl⟩
    | _ => exact ⟨[], _, rfl, rfl⟩

private theorem fieldSplit (xs : List Item) :
    ∃ vs tail, fields xs = (vs, tail) ∧ xs = vs.map Item.descriptor ++ tail := by
  induction xs with
  | nil => exact ⟨[], [], rfl, rfl⟩
  | cons x xs ih =>
    cases x with
    | descriptor v =>
      obtain ⟨vs, tail, eq, rfl⟩ := ih
      exact ⟨v :: vs, tail, by simp [fields, eq], rfl⟩
    | _ => exact ⟨[], _, rfl, rfl⟩

private theorem rebuilt {js : List Field} {last : Field} {xs : List Item} {cs : Groups}
    {stop : List Event} {ss : Samples} (ok : batches last js xs = some (cs, stop, ss)) :
    xs = body last stop js cs ss := by
  induction js generalizing xs cs ss with
  | nil =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases x with
      | owner j =>
        obtain ⟨es, tail, ev, rfl⟩ := eventSplit xs
        rw [batches, ev] at ok
        by_cases h : j = last ∧ tail = []
        · obtain ⟨rfl, rfl⟩ := h
          simp [guard] at ok
          obtain ⟨rfl, rfl, rfl⟩ := ok
          simp [body]
        · simp [guard, h] at ok
          contradiction
      | _ => contradiction
  | cons j js ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases x with
      | owner k =>
        obtain ⟨es, rest, ev, rfl⟩ := eventSplit xs
        obtain ⟨vs, tail, fv, rfl⟩ := fieldSplit rest
        by_cases same : k = j
        · subst k
          cases next : batches last js tail with
          | none => simp [batches, ev, fv, guard, next] at ok
          | some result =>
            obtain ⟨later, done, more⟩ := result
            simp [batches, ev, fv, guard, next] at ok
            obtain ⟨rfl, rfl, rfl⟩ := ok
            rw [ih next]
            rfl
        · simp [batches, guard, same] at ok
          contradiction
      | _ => contradiction

private theorem original {base : Option Nat} {js : List Field} {last : Field} {cs : Groups}
    {stop : List Event} {ss : Samples} {xs : List Item}
    (ok : separate js last xs = some (base, cs, stop, ss)) :
    xs = file base js last cs stop ss := by
  cases xs with
  | nil => cases js <;> contradiction
  | cons x xs =>
    cases x with
    | base p =>
      rw [separate] at ok
      obtain ⟨⟨ys, es, vs⟩, eq, same⟩ := Option.map_eq_some_iff.mp ok
      cases same
      rw [rebuilt eq]
      rfl
    | owner j =>
      simp only [separate] at ok
      obtain ⟨⟨ys, es, vs⟩, eq, same⟩ := Option.map_eq_some_iff.mp ok
      cases same
      exact rebuilt eq
    | _ => cases js <;> contradiction

theorem unique {base : Option Nat} {js : List Field} {last : Field} {cs : Groups}
    {stop : List Event} {ss : Samples} {ns : List Nat}
    (a : cs.length = js.length) (b : ss.length = js.length)
    (ok : LocalArenaWire.check ns (file base js last cs stop ss) = true) (raw : List Nat) :
    read js last raw = some (base, cs, stop, ss) ↔ raw = LocalWire.bytes ns := by
  constructor
  · intro seen
    obtain ⟨_, parsed, grouped⟩ := Option.bind_eq_some_iff.mp seen
    rw [original grouped] at parsed
    exact (LocalArenaWire.recover ok raw).mp parsed
  · rintro rfl
    exact recover a b ok

theorem controls :
    let j := [123,125]
    let e := Item.event (.grant ⟨1,8,1⟩)
    let v := Item.descriptor (8,0)
    let h := Item.owner j
    (separate [j] j [h,e,v,h]).isSome = true ∧
    (separate [j] j [h,h]).isSome = true ∧
    (separate [j] j [h,v,e,h]).isNone = true ∧
    (separate [j] j [h,e,h,v]).isNone = true ∧
    (separate [j] j [h,e,v]).isNone = true ∧
    (separate [j] j [h,h,h]).isNone = true ∧
    (separate [j] j [h,.base 8,h]).isNone = true ∧
    (separate [j] j [.owner [123,48,125],h]).isNone = true := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``inverse
  checkNativeProofAxioms ``recover
  checkNativeProofAxioms ``unique
  checkNativeProofAxioms ``controls

end NativeProof.LocalArenaGroups
