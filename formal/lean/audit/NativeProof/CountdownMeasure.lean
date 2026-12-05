import audit.NativeProof.CountdownMeasureSource
import Makoto.Proof.Termination

namespace NativeProof.CountdownMeasure

inductive CarrierKind | integer | sequence | other deriving DecidableEq
inductive Shape | scalar (id : Nat) | interval (hi lo : Nat) | length (id : Nat) deriving DecidableEq

def position (formals : List Nat) (src : Nat → CarrierKind) (id : Nat) (ty : CarrierKind) : Option Nat :=
  if src id = ty then
    formals.findIdx? (fun k => if sameFormal then k == id else k != id)
  else none

def select (ps : List Nat) (src : Nat → CarrierKind) : Shape → Option Shape
  | .scalar x => return .scalar (← position ps src x .integer)
  | .length x => return .length (← position ps src x .sequence)
  | .interval a b => do
    let hi ← position ps src (if sourceOrder then a else b) .integer
    let lo ← position ps src (if sourceOrder then b else a) .integer
    if (if distinctEnds then hi != lo else hi == lo) then some (.interval hi lo) else none

def typed (s : Nat → CarrierKind) : Shape → Bool
  | .scalar i => s i == .integer
  | .length i => s i == .sequence
  | .interval hi lo => if bothIntegers then s hi == .integer && s lo == .integer
                       else s hi == .integer || s lo == .integer

def required (s : Nat → CarrierKind) : Shape → Prop
  | .scalar i => s i = .integer
  | .length i => s i = .sequence
  | .interval hi lo => s hi = .integer ∧ s lo = .integer

theorem carriers (s : Nat → CarrierKind) (k : Shape) (ok : typed s k = true) : required s k := by
  cases k <;> simpa [typed,required,bothIntegers] using ok

def val (integer : Nat → Int) (length : Nat → Nat) : Shape → Int
  | .scalar i => integer i
  | .interval hi lo => integer hi - integer lo
  | .length i => length i

private theorem found {ps : List Nat} {sorts : Nat → CarrierKind} {name ix : Nat} {ty : CarrierKind}
    (ok : position ps sorts name ty = some ix) :
    ps.getD ix 0 = name := by
  simp only [position, sameFormal, ↓reduceIte] at ok
  by_cases ht : sorts name = ty
  · simp [ht] at ok
    obtain ⟨inRange, hit, _⟩ := List.findIdx?_eq_some_iff_getElem.mp ok
    simpa [List.getD, List.getElem?_eq_getElem inRange] using (beq_iff_eq.mp hit)
  · simp [ht] at ok

theorem selects_value (ps : List Nat) (sorts : Nat → CarrierKind) (source chosen : Shape)
    (i : Nat → Int) (l : Nat → Nat) (ok : select ps sorts source = some chosen) :
    val (fun k => i (ps.getD k 0)) (fun k => l (ps.getD k 0)) chosen = val i l source := by
  cases source with
  | scalar x =>
    cases h : position ps sorts x .integer <;> simp [select,h] at ok
    subst chosen; simp only [val, found h]
  | length x =>
    cases h : position ps sorts x .sequence <;> simp [select,h] at ok
    subst chosen; simp only [val, found h]
  | interval a b =>
    cases ha : position ps sorts a .integer <;> simp [select,sourceOrder,ha] at ok
    cases hb : position ps sorts b .integer <;> simp [hb] at ok
    rename_i hi lo
    by_cases different : hi = lo
    · simp [different, distinctEnds] at ok
    · simp [different, distinctEnds] at ok
      subst chosen
      simp only [val, found ha, found hb]


inductive Raw
  | localVar (id : Nat) | sub (left right : Raw) | seqLen (child : Raw) | other
  deriving DecidableEq

/-- Syntax of the three recognized forms, before looking up a formal. -/
def shape : Raw → Option Shape
  | .localVar i => some (.scalar i)
  | .sub (.localVar a) (.localVar b) => some (.interval a b)
  | .seqLen (.localVar i) => some (.length i)
  | _ => none

def statement (measures : List (CarrierKind × Raw)) : Option Raw := do
  let (kind, expr) ← if singleton then
    match measures with | [head] => some head | _ => none
    else measures.head?
  if (if integerMeasure then kind == .integer else kind != .integer) then some expr else none

theorem one_integer (measures : List (CarrierKind × Raw)) (expr : Raw) :
    statement measures = some expr ↔ measures = [(.integer, expr)] := by
  cases measures with
  | nil => simp [statement, singleton]
  | cons m tail =>
    obtain ⟨kind, term⟩ := m
    cases tail with
    | nil => cases kind <;> simp [statement, singleton, integerMeasure]
    | cons n ns => simp [statement, singleton]

def admit (ps : List Nat) (sorts : Nat → CarrierKind) (measures : List (CarrierKind × Raw)) :=
  do
    let term ← statement measures
    let raw ← shape term
    select ps sorts raw

theorem distinct_interval (ps : List Nat) (sorts : Nat → CarrierKind) (a b hi lo : Nat)
    (ok : select ps sorts (.interval a b) = some (.interval hi lo)) : hi ≠ lo := by
  cases ha : position ps sorts a .integer <;> simp [select, sourceOrder, ha] at ok
  cases hb : position ps sorts b .integer <;> simp [hb, distinctEnds] at ok
  obtain ⟨ne, rfl, rfl⟩ := ok
  exact ne

structure Rank where
  shape : Shape
  offset : Int
  deriving DecidableEq

def expected (k : Shape) : Rank :=
  ⟨match k with
    | .interval hi lo => if emittedOrder then .interval hi lo else .interval lo hi
    | k => k, if addOne then 1 else 0⟩

def checked (actual : List Rank) (k : Shape) : Prop :=
  if exactRank then actual = [expected k] else actual ≠ []

/-- The actual single toNat component accepted by the declaration check
has the mathematical rank of the original source measure at every assignment. -/
theorem emitted (ps : List Nat) (sorts : Nat → CarrierKind) (source chosen : Shape)
    (i : Nat → Int) (l : Nat → Nat) (actual : List Rank)
    (selected : select ps sorts source = some chosen) (ok : checked actual chosen) :
    actual.map (fun r => (val (fun k => i (ps.getD k 0)) (fun k => l (ps.getD k 0)) r.shape + r.offset).toNat) =
      [(val i l source + 1).toNat] := by
  simp only [checked,exactRank,↓reduceIte] at ok
  subst actual
  have e : expected chosen = ⟨chosen,1⟩ := by cases chosen <;> rfl
  rw [e]
  exact congrArg (fun v : Int => [(v + 1).toNat]) (selects_value ps sorts source chosen i l selected)

/-- A successfully checked rank belongs to the only original measure and
computes exactly its source value at every assignment of the formals. -/
theorem source_rank (ps : List Nat) (sorts : Nat → CarrierKind)
    (measures : List (CarrierKind × Raw)) (chosen : Shape) (actual : List Rank)
    (i : Nat → Int) (l : Nat → Nat) (ok : admit ps sorts measures = some chosen)
    (rank : checked actual chosen) :
    ∃ term raw, measures = [(.integer, term)] ∧ shape term = some raw ∧
      actual.map (fun r => (val (fun k => i (ps.getD k 0)) (fun k => l (ps.getD k 0))
        r.shape + r.offset).toNat) = [(val i l raw + 1).toNat] := by
  cases term : statement measures with
  | none => simp [admit, term] at ok
  | some t =>
    cases raw : shape t with
    | none => simp [admit, term, raw] at ok
    | some r =>
      have selected : select ps sorts r = some chosen := by simpa [admit, term, raw] using ok
      exact ⟨t, r, (one_integer measures t).mp term, raw, emitted ps sorts r chosen i l actual selected rank⟩

end NativeProof.CountdownMeasure
