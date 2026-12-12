import Init

/-! Local soundness of `linear4/constructor.rs::equality` for a positive
equality in either orientation. The caller must identify the actual datatype,
constructor, tag and complete ordered list of its active projectors. Here
those data are fixed, and all terms are interpreted in one valuation. -/

namespace NativeProof.ConstructorEquality

/-- Each payload position may have a different carrier. -/
def Fields : List Type → Type
  | [] => Unit
  | α :: rest => α × Fields rest

/-- Start with the tag test and conjoin one field equality at a time,
in the same left-associated order as the preparation loop. -/
def checks : (types : List Type) → Prop → Fields types → Fields types → Prop
  | [], acc, _, _ => acc
  | _ :: rest, acc, x, y => checks rest (acc ∧ x.1 = y.1) x.2 y.2

theorem allFields (types : List Type) (acc : Prop) (x y : Fields types)
    (h : checks types acc x y) : acc ∧ x = y := by
  induction types generalizing acc with
  | nil => exact ⟨h, Subsingleton.elim (α := Unit) x y⟩
  | cons α rest ih =>
    obtain ⟨⟨ha, first⟩, tail⟩ := ih (acc ∧ x.1 = y.1) x.2 y.2 h
    exact ⟨ha, Prod.ext first tail⟩

/-- On the matching tag, rebuilding from the active projections returns
the original value. No law about projections on other tags is needed. -/
theorem reconstruct {V : Type} {types : List Type} (tag : V → Int) (k : Int)
    (project : V → Fields types) (ctor : Fields types → V)
    (rebuild : ∀ v, tag v = k → ctor (project v) = v)
    (v : V) (args : Fields types)
    (h : checks types (tag v = k) (project v) args) :
    v = ctor args ∧ ctor args = v := by
  obtain ⟨ht, he⟩ := allFields types _ _ _ h
  have eq := (rebuild v ht).symm.trans (congrArg ctor he)
  exact ⟨eq, eq.symm⟩

/- The Shape fixture from replay_tests/linear4.rs. Ukehi emits integer
carriers for the u32 fields and zero on inactive integer projections. -/
inductive Shape where
  | circle (r : Int)
  | square (a b : Int)
  | empty

def tagShape : Shape → Int
  | .circle _ => 0
  | .square _ _ => 1
  | .empty => 2

def first : Shape → Int
  | .circle _ => 0
  | .square a _ => a
  | .empty => 0

def second : Shape → Int
  | .circle _ => 0
  | .square _ b => b
  | .empty => 0

theorem squareEq (s : Shape) (a b : Int)
    (h : (tagShape s = 1 ∧ first s = a) ∧ second s = b) :
    Shape.square a b = s := by
  let project : Shape → Fields [Int, Int] := fun x => (first x, second x, ())
  let ctor : Fields [Int, Int] → Shape := fun args => .square args.1 args.2.1
  have rebuild : ∀ x, tagShape x = 1 → ctor (project x) = x := by
    intro x ht
    cases x with
    | square => rfl
    | circle => exact False.elim ((by decide : (0 : Int) ≠ 1) ht)
    | empty => exact False.elim ((by decide : (2 : Int) ≠ 1) ht)
  exact (reconstruct (types := [Int, Int]) tagShape 1 project ctor rebuild s (a, b, ()) h).2

/-- A nullary variant needs just its own tag. -/
theorem emptyEq (s : Shape) (h : tagShape s = 2) : s = .empty := by
  have rebuild : ∀ x, tagShape x = 2 → Shape.empty = x := by
    intro x ht
    cases x with
    | empty => rfl
    | circle => exact False.elim ((by decide : (0 : Int) ≠ 2) ht)
    | square => exact False.elim ((by decide : (1 : Int) ≠ 2) ht)
  exact (reconstruct (types := []) tagShape 2 (fun _ => ()) (fun _ => .empty)
    rebuild s () h).1

/- Result<u128, u8> in the source regression. The statement holds on
the full integer carriers, so no machine range premise is necessary. -/
inductive Result where
  | ok (x : Int)
  | err (e : Int)

def tagResult : Result → Int
  | .ok _ => 0
  | .err _ => 1

def okValue : Result → Int
  | .ok x => x
  | .err _ => 0

theorem okEq (r : Result) (x : Int) (h : tagResult r = 0 ∧ okValue r = x) :
    r = .ok x := by
  let project : Result → Fields [Int] := fun v => (okValue v, ())
  let ctor : Fields [Int] → Result := fun args => .ok args.1
  have rebuild : ∀ v, tagResult v = 0 → ctor (project v) = v := by
    intro v ht
    cases v with
    | ok => rfl
    | err => cases ht
  exact (reconstruct (types := [Int]) tagResult 0 project ctor rebuild r (x, ()) h).1

/-- Tag alone, omitting either field, and omitting the tag all admit
false equalities. In the last case both inactive projections return zero. -/
theorem counterexamples :
    (∃ s, tagShape s = 1 ∧ s ≠ .square 4 7) ∧
    (∃ s, tagShape s = 1 ∧ second s = 7 ∧ s ≠ .square 4 7) ∧
    (∃ s, tagShape s = 1 ∧ first s = 4 ∧ s ≠ .square 4 7) ∧
    (∃ s, first s = 0 ∧ second s = 0 ∧ s ≠ .square 0 0) := by
  have badFirst : (5 : Int) ≠ 4 := by decide
  have badSecond : (8 : Int) ≠ 7 := by decide
  exact ⟨⟨.square 5 8, rfl, fun h => badFirst (congrArg first h)⟩,
    ⟨.square 5 7, rfl, rfl, fun h => badFirst (congrArg first h)⟩,
    ⟨.square 4 8, rfl, rfl, fun h => badSecond (congrArg second h)⟩,
    ⟨.empty, rfl, rfl, by intro h; cases h⟩⟩

end NativeProof.ConstructorEquality
