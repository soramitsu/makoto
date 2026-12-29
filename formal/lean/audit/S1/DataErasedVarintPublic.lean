import DataErasedVarintComplete

/-! Check the published reader and writer contracts at the boundary.
    The result of unwrapping an error stays unspecified. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Public
open Schema Little Interleaved
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 8192
attribute [local instance] wire

def slots : Env :=
  ⟨[some (x 0),some (x 1),some (x 2),some (x 3)],
    [some (x 4),some (x 5),some (x 6),some (x 7)],some (x 8),[]⟩

def assign (v : View) : Valuation
  | .free 0 _ => v.cur 0
  | .free 1 _ => v.cur 1
  | .free 2 _ => v.cur 2
  | .free 3 _ => v.cur 3
  | .free 4 _ => v.old 0
  | .free 5 _ => v.old 1
  | .free 6 _ => v.old 2
  | .free 7 _ => v.old 3
  | .free 8 _ => v.result
  | _ => .unit

def agrees (p : Program) (cs : List Clause) (ts : List Term) :=
  decide (cs.map (fun c => render p slots true c.prop) = ts.map some)

variable {p : Program} {v : View} {cs : List Clause} {ts : List Term}

private theorem showsAll : Shows p (assign v) slots v := by
  constructor
  · intro l t ok
    match l with
    | 0 | 1 | 2 | 3 | _+4 => simp [slots] at ok <;> subst t <;> rfl
  · intro l t ok
    match l with
    | 0 | 1 | 2 | 3 | _+4 => simp [slots] at ok <;> subst t <;> rfl
  · intro t ok; simp [slots] at ok; subst t; rfl
  · simp [slots]

theorem matched (ok : agrees p cs ts = true) :
    (∀ c ∈ cs, (mean p v c.prop).yes) ↔ ∀ t ∈ ts, t.holds p (assign v) := by
  have same := of_decide_eq_true ok
  constructor
  · intro all t mem
    have got := List.mem_map_of_mem (f := some) mem
    rw [← same] at got
    obtain ⟨c,inside,eq⟩ := List.mem_map.mp got
    have right : t.holds p (assign v) ↔ _ := renders c.prop showsAll eq
    exact right.mpr (all c inside)
  · intro all c mem
    have got := List.mem_map_of_mem (f := fun d : Clause => render p slots true d.prop) mem
    rw [same] at got
    obtain ⟨t,inside,eq⟩ := List.mem_map.mp got
    have right : t.holds p (assign v) ↔ _ := renders c.prop showsAll eq.symm
    exact right.mp (all t inside)

def capacity := [(Little.add (x 1) (size (x 2))).le (.len (x 0))]

def encoding :=
  [(x 8).eq (Little.add (x 1) (size (x 2))),(x 1).lt (x 8),
    shape (x 0) (x 1) (x 8),minimal (x 0) (x 1) (x 8),
    (read0 (x 0) (x 1) (x 8)).eq (x 2),wrote (x 4) (x 0) (x 1) (x 8)]

def positions := [fits (x 0) (x 2) (x 1)]

def decoding (other : Term) :=
  let good := success (x 8)
  let expected := call 5 (x 0) (x 6) (x 1) (x 3)
  [good.imp expected,expected.imp good,
   good.imp ((((x 6).lt (x 2)).and ((x 2).le (x 1))).and ((Scan.sub (x 2) (x 6)).le (.int 10))),
   good.imp ((x 2).eq (plus (stopAt10 (x 0) (x 6) (x 1)) 1)),
   good.imp ((Fold.unwrap (x 8) other).eq (read0 (x 0) (x 6) (x 2))),
   (Fold.tag (x 8) 1).imp ((x 2).eq (x 6))]

def unused (p : Program) (f : Func) : Term :=
  (f.ensures.findSome? fun c => (render p slots true c.prop).bind fallback).getD .nil

def writer (p : Program) (f : Func) :=
  decide (parameters f.params = true ∧ f.ret = .Int .Usize ∧ f.mayDiverge = false ∧
    (f.locals[0]?).map LocalDecl.ty = some (.Slice (.Int .U8)) ∧
    (f.locals[1]?).map LocalDecl.ty = some (.Int .Usize) ∧
    (f.locals[2]?).map LocalDecl.ty = some (.Int .U64)) &&
    agrees p f.requires capacity && agrees p f.ensures encoding

def modes : List Param → Bool
  | [⟨0,.Ref⟩,⟨1,.Value⟩,⟨2,.RefMut⟩,⟨3,.Value⟩] => true
  | _ => false

def reader (p : Program) (f : Func) :=
  decide (modes f.params = true ∧ f.ret = .Enum 3 ∧ f.mayDiverge = false ∧
    (f.locals[0]?).map LocalDecl.ty = some (.Slice (.Int .U8)) ∧
    (f.locals[1]?).map LocalDecl.ty = some (.Int .Usize) ∧
    (f.locals[2]?).map LocalDecl.ty = some (.Int .Usize) ∧
    (f.locals[3]?).map LocalDecl.ty = some .Bool) &&
    agrees p f.requires positions && agrees p f.ensures (decoding (unused p f))

def resultType (p : Program) :=
  match p.types[3]? with
  | some (.Enum d) => decide (d.variants = ["Ok","Err"] ∧ d.payloads = [[Ty.Int .U64],[Ty.Enum 0]])
  | _ => false

def inspect (bs : List UInt8) (fuel : Nat) :
    Option (Program × Func × Block × Func × Block) := do
  let (p,_,_,_) ← Varint.verify bs fuel
  let w ← p.fns[7]?
  let write ← w.body
  let r ← p.fns[8]?
  let read ← r.body
  guard (resultType p && wide (project p) && writer p w && writer (project p) w &&
    reader p r && reader (project p) r)
  return (p,w,write,r,read)

#print axioms matched
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Public
