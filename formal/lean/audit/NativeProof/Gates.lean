import Std

/-! Soundness of the local truth-table operations used by the optimized
shared-formula worklist. A signed assignment may trigger any gate or parent. -/
namespace NativeProof.Gates

inductive Op where | neg | conj | disj | iff
  deriving DecidableEq
inductive Slot where | output | left | right
abbrev Choice := List (List (Slot × Bool))

def requirement (s : Slot) (b : Bool) : Choice := [[(s,b)]]
def splitLeft : Choice := [ [(Slot.left,true)], [(Slot.left,false)] ]

def table (op : Op) (out a b : Option Bool) : Choice :=
  match op with
  | .neg =>
    match out, a with
    | some v, _ => requirement .left (!v)
    | _, some v => requirement .output (!v)
    | _, _ => [[]]
  | .conj | .disj =>
    let decisive := op == .disj
    if a == some decisive || b == some decisive then requirement .output decisive
    else if a.isSome && b.isSome then requirement .output (!decisive)
    else match out with
      | none => [[]]
      | some v => if v != decisive then [[(.left,v), (.right,v)]]
                  else if a.isSome then requirement .right v
                  else if b.isSome then requirement .left v
                  else splitLeft
  | .iff =>
    match out,a,b with
    | _, some x, some y => requirement .output (x == y)
    | some v, some x, _ => requirement .right (v == x)
    | some v, _, some y => requirement .left (v == y)
    | some _, none, none => splitLeft
    | _, _, _ => [[]]

def meaning : Op → Bool → Bool → Bool
  | .neg, a, _ => !a
  | .conj, a, b => a && b
  | .disj, a, b => a || b
  | .iff, a, b => a == b

def compatible (known : Option Bool) (actual : Bool) : Bool :=
  known.isNone || known == some actual

def checkCase (op : Op) (out a b : Option Bool) (x y : Bool) :=
  let truth := meaning op x y
  let val := fun s => match s with
    | Slot.output => truth
    | Slot.left => x
    | Slot.right => y
  !(compatible out truth && compatible a x && compatible b y) ||
    (table op out a b).any (fun branch => branch.all (fun (slot,v) => val slot == v))

private def states : List (Option Bool) := [none, some false, some true]
private def bits : List Bool := [false, true]
private def ops : List Op := [.neg,.conj,.disj,.iff]

private theorem exhaustive :
    ops.all (fun op => states.all (fun o => states.all (fun a => states.all (fun b =>
      bits.all (fun x => bits.all (fun y => checkCase op o a b x y)))))) = true := by decide

private theorem allStates (s : Option Bool) : s ∈ states := by
  cases s with
  | none => decide
  | some v => cases v <;> decide

/-- Every genuine valuation of the three gate ports survives at least one
proposed continuation. This includes propagation from children into parents
and from parents into children, regardless of the worklist order. -/
theorem propagation_preserves (op : Op) (o a b : Option Bool) (x y : Bool) :
    checkCase op o a b x y = true := by
  have all := exhaustive
  simp only [List.all_eq_true] at all
  exact all op (by cases op <;> decide) o (allStates _) a (allStates _) b (allStates _)
    x (by cases x <;> decide) y (by cases y <;> decide)

end NativeProof.Gates
