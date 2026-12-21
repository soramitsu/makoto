import Std

/- Raw Rules 2 syntax for word and Boolean control flow. Variable indices
   refer to binder positions. Truth values and Boolean data have distinct
   sorts, with the same numeric codes for their two possible values. -/
namespace Makoto.S1.Bridge

inductive Carrier where
  | int | bool
  deriving DecidableEq

inductive Term where
  | var (i : Nat)
  | int (n : Int)
  | bool (b : Bool)
  | truth (b : Bool)
  | add (a b : Term)
  | sub (a b : Term)
  | mul (a b : Term)
  | eq (a b : Term)
  | ne (a b : Term)
  | lt (a b : Term)
  | le (a b : Term)
  | gt (a b : Term)
  | ge (a b : Term)
  | and (a b : Term)
  | or (a b : Term)
  | imp (a b : Term)
  | iff (a b : Term)
  | not (a : Term)
  | decide (a : Term)
  | bnot (a : Term)
  | neg (a : Term)
  | ite (c a b : Term)
  deriving DecidableEq

abbrev Env := Nat → Int

def Term.val (ρ : Env) : Term → Int
  | .var i => ρ i
  | .int n => n
  | .bool b | .truth b => if b then 1 else 0
  | .add a b => a.val ρ + b.val ρ
  | .sub a b => a.val ρ - b.val ρ
  | .mul a b => a.val ρ * b.val ρ
  | .eq a b => if a.val ρ = b.val ρ then 1 else 0
  | .ne a b => if a.val ρ ≠ b.val ρ then 1 else 0
  | .lt a b => if a.val ρ < b.val ρ then 1 else 0
  | .le a b => if a.val ρ ≤ b.val ρ then 1 else 0
  | .gt a b => if a.val ρ > b.val ρ then 1 else 0
  | .ge a b => if a.val ρ ≥ b.val ρ then 1 else 0
  | .and a b => if a.val ρ = 1 ∧ b.val ρ = 1 then 1 else 0
  | .or a b => if a.val ρ = 1 ∨ b.val ρ = 1 then 1 else 0
  | .imp a b => if a.val ρ = 1 → b.val ρ = 1 then 1 else 0
  | .iff a b => if a.val ρ = 1 ↔ b.val ρ = 1 then 1 else 0
  | .not a | .bnot a => if a.val ρ = 1 then 0 else 1
  | .decide a => if a.val ρ = 1 then 1 else 0
  | .neg a => -a.val ρ
  | .ite c a b => if c.val ρ = 1 then a.val ρ else b.val ρ

def Term.holds (ρ : Env) (t : Term) := t.val ρ = 1

def Holds (hs : List Term) (ρ : Env) := ∀ h ∈ hs, h.holds ρ

def FitsAt (ρ : Env) (i : Nat) : List (String × Carrier) → Prop
  | [] => True
  | (_, .bool) :: bs => (ρ i = 0 ∨ ρ i = 1) ∧ FitsAt ρ (i+1) bs
  | (_, .int) :: bs => FitsAt ρ (i+1) bs

def Fits (bs : List (String × Carrier)) (ρ : Env) := FitsAt ρ 0 bs

structure Goal where
  id : String
  kind : String
  binders : List (String × Carrier)
  hyps : List Term
  claim : Term
  deriving DecidableEq

def Goal.valid (g : Goal) := ∀ ρ, Fits g.binders ρ → Holds g.hyps ρ → g.claim.holds ρ
def Valid (gs : List Goal) := ∀ g ∈ gs, g.valid

theorem valid_cons {g : Goal} {gs : List Goal}
    (head : g.valid) (tail : Valid gs) : Valid (g :: gs) := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact head
  · exact tail _ m

-- Discharge a concrete list one obligation at a time. This uses only
-- the raw syntax and the binders' carriers. No solver certificate or
-- rendered statement is used as a proof of the underlying proposition.
macro "flow_valid" : tactic =>
  `(tactic| (
    repeat
      refine valid_cons ?_ ?_
      · simp [Goal.valid, Fits, FitsAt, Holds, Term.holds, Term.val]
        all_goals intros
        all_goals omega
    simp [Valid]))

inductive Kind where
  | int | bool | prop
  deriving DecidableEq

def Carrier.kind : Carrier → Kind
  | .int => .int
  | .bool => .bool

-- Check both operands, including every guarded subterm, even if a given
-- valuation could never reach that operand.
-- Signed Core contracts use negative decimal literals directly. Existing
-- unsigned projections keep their nonnegative-literal check by default.
def Term.infer (bs : List (String × Carrier)) (signed : Bool := false) : Term → Option Kind
  | .var i => bs[i]?.map fun b => b.2.kind
  | .int n => if signed ∨ 0 ≤ n then some .int else none
  | .bool _ => some .bool
  | .truth _ => some .prop
  | .add a b | .sub a b | .mul a b =>
    if a.infer bs signed = some .int ∧ b.infer bs signed = some .int then some .int else none
  | .lt a b | .le a b | .gt a b | .ge a b =>
    if a.infer bs signed = some .int ∧ b.infer bs signed = some .int then some .prop else none
  | .eq a b | .ne a b => do
    let k ← a.infer bs signed
    guard (k ≠ .prop ∧ b.infer bs signed = some k)
    return .prop
  | .and a b | .or a b | .imp a b | .iff a b =>
    if a.infer bs signed = some .prop ∧ b.infer bs signed = some .prop then some .prop else none
  | .not a => if a.infer bs signed = some .prop then some .prop else none
  | .decide a => if a.infer bs signed = some .prop then some .bool else none
  | .bnot a => if a.infer bs signed = some .bool then some .bool else none
  | .neg a => if a.infer bs signed = some .int then some .int else none
  | .ite c a b => do
    let k ← a.infer bs signed
    guard (c.infer bs signed = some .prop ∧ b.infer bs signed = some k)
    return k

def Goal.wellFormed (g : Goal) (signed : Bool := false) : Bool :=
  (g.claim :: g.hyps).all (fun t => t.infer g.binders signed == some .prop)

def Carrier.render : Carrier → String
  | .int => "Int"
  | .bool => "Bool"

-- Match the printer's declaration-wide fallback counter. At most as
-- many distinct fallback names can be occupied as there are active names.
private def unused (active : List String) (z : Nat) : Nat → String × Nat
  | 0 => ("z" ++ toString z,z+1)
  | n+1 =>
    let name := "z" ++ toString z
    if active.contains name then unused active (z+1) n else (name,z+1)

def Goal.names (g : Goal) : List String :=
  let placed := g.binders.foldl (fun (active,z) (wanted,_) =>
    let (name,next) := if active.contains wanted then unused active z active.length else (wanted,z)
    (name :: active,next)) (([] : List String),0)
  placed.1.reverse

private def enclose (atomic : Bool) (body : String) :=
  if atomic then "(" ++ body ++ ")" else body

def Term.renderAt (names : List String) (atomic : Bool) : Term → String
  | .var i => names[i]?.getD "?"
  | .int n => "(" ++ toString n ++ " : Int)"
  | .bool b => if b then "true" else "false"
  | .truth b => if b then "True" else "False"
  | .add a b => enclose atomic (a.renderAt names true ++ " + " ++ b.renderAt names true)
  | .sub a b => enclose atomic (a.renderAt names true ++ " - " ++ b.renderAt names true)
  | .mul a b => enclose atomic (a.renderAt names true ++ " * " ++ b.renderAt names true)
  | .eq a b => enclose atomic (a.renderAt names true ++ " = " ++ b.renderAt names true)
  | .ne a b => enclose atomic (a.renderAt names true ++ " ≠ " ++ b.renderAt names true)
  | .lt a b => enclose atomic (a.renderAt names true ++ " < " ++ b.renderAt names true)
  | .le a b => enclose atomic (a.renderAt names true ++ " ≤ " ++ b.renderAt names true)
  | .gt a b => enclose atomic (a.renderAt names true ++ " > " ++ b.renderAt names true)
  | .ge a b => enclose atomic (a.renderAt names true ++ " ≥ " ++ b.renderAt names true)
  | .and a b => enclose atomic (a.renderAt names true ++ " ∧ " ++ b.renderAt names true)
  | .or a b => enclose atomic (a.renderAt names true ++ " ∨ " ++ b.renderAt names true)
  | .imp a b => enclose atomic (a.renderAt names true ++ " → " ++ b.renderAt names true)
  | .iff a b => enclose atomic (a.renderAt names true ++ " ↔ " ++ b.renderAt names true)
  | .not a => enclose atomic ("¬" ++ a.renderAt names true)
  | .decide a => enclose atomic ("decide " ++ a.renderAt names true)
  | .bnot a => enclose atomic ("!" ++ a.renderAt names true)
  | .neg a => enclose atomic ("-" ++ a.renderAt names true)
  | .ite c a b => enclose atomic ("if " ++ c.renderAt names false ++ " then " ++
      a.renderAt names true ++ " else " ++ b.renderAt names true)

-- Keep each line ending in its original position. Comparing lines in
-- the kernel avoids repeatedly rebuilding long statement prefixes.
def Goal.lines (g : Goal) : List String :=
  let names := g.names
  let indent := if names.isEmpty then "" else "  "
  let vars := (names.zip g.binders).map fun (n,_,k) => " (" ++ n ++ " : " ++ k.render ++ ")"
  let head := if names.isEmpty then [] else ["∀" ++ String.join vars ++ ",\n"]
  let hyps := g.hyps.zipIdx.map fun (h,i) =>
    indent ++ "(h" ++ toString (i+1) ++ " : " ++ h.renderAt names false ++ ") →\n"
  head ++ hyps ++ [indent ++ g.claim.renderAt names false]

def Goal.render (g : Goal) : String := String.join g.lines

structure Inventory where
  rules : Nat
  goals : List Goal
  statements : List (List String)
  deriving DecidableEq

def Inventory.scoped (inv : Inventory) (signed : Bool := false) : Bool :=
  inv.rules == 2 && decide (inv.goals.map Goal.id).Nodup &&
    inv.goals.all (fun g => g.wellFormed signed)

def Inventory.wellFormed (inv : Inventory) (signed : Bool := false) : Bool :=
  inv.scoped signed && inv.statements == inv.goals.map Goal.lines

theorem Inventory.rendered {inv : Inventory} {signed : Bool} (ok : inv.wellFormed signed = true) :
    inv.statements.map String.join = inv.goals.map Goal.render := by
  simp only [wellFormed,Bool.and_eq_true,beq_iff_eq] at ok
  rw [ok.2,List.map_map]
  rfl

end Makoto.S1.Bridge
