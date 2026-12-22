import CarryBodySail

/-! C values in the generated subset. A scalar or tuple cell belongs
to a lexical scope. Globals are available only after RECREATE. The
initial bytes of the scratch globals and output never become operands.
Tuple lifetime calls affect the dynamic first component. -/
namespace NiuePay.CarryBody.C
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

inductive Kind where
  | big | bits | machine | fixed | flag | bit | tuple
  deriving DecidableEq, BEq, Repr

structure Cell where
  kind : Kind
  depth : Nat := 0
  live : Bool := true
  first : Option Expr := none
  second : Option Expr := none

abbrev Env := List (String × Cell)

structure State where
  cells : Env
  depth : Nat := 0
  jump : Option String := none
  returned : Option Expr := none

def State.get (s : State) (name : String) (k : Kind) : Option Cell := do
  let a ← s.cells.lookup name
  guard (a.kind == k)
  return a

def State.read (s : State) (n : String) (k : Kind) : Option Expr := do
  let a ← s.get n k
  guard a.live
  a.first

def State.declare (s : State) (n : String) (a : Cell) : Option State := do
  guard (s.cells.lookup n).isNone
  return {s with cells := (n,{a with depth := s.depth})::s.cells}

def replaceCell (name : String) (c : Cell) : Env → Env
  | [] => []
  | (key,a)::tail =>
    if key == name then (key,c)::tail else (key,a)::replaceCell name c tail

def State.put (s : State) (name : String) (a : Cell) :=
  {s with cells := replaceCell name a s.cells}

def State.write (s : State) (name : String) (kind : Kind) (v : Expr) : Option State := do
  let a ← s.get name kind
  guard a.live
  return s.put name {a with first := some v}

def State.openCell (s : State) (n : String) (k : Kind) : Option State := do
  let a ← s.get n k
  guard (!a.live && a.first.isNone && a.second.isNone)
  return s.put n {a with live := true}

def State.closeTuple (s : State) (n : String) : Option State := do
  let a ← s.get n .tuple
  guard (a.live && a.depth > 0)
  return s.put n {a with live := false, first := none, second := none}

def State.copyTuple (s : State) (dest src : String) : Option State := do
  let a ← s.get dest .tuple
  let b ← s.get src .tuple
  guard (a.live && b.live && b.first.isSome && b.second.isSome && dest != src)
  return s.put dest {a with first := b.first, second := b.second}

def State.leave (s : State) : Option State := do
  guard (s.depth > 0)
  guard (s.cells.all fun (_,v) => v.depth != s.depth || v.kind != .tuple || !v.live)
  return {s with cells := s.cells.filter (fun (_,v) => v.depth != s.depth), depth := s.depth-1}

structure Proc where
  globals : Rows
  startup : Rows
  body : Rows
  finish : Rows

private def staticCell (s : State) : Row → Option State
  | ["sail_int ",n,";"] => s.declare n {kind := .big, live := false}
  | ["lbits ",n,";"] => s.declare n {kind := .bits, live := false}
  | _ => none

/-- The globals of each function have one startup CREATE and one
shutdown KILL in reverse order. Their scratch values are unavailable
at call entry, including on subsequent calls. -/
def initial (p : Proc) (formals : Env) : Option State := do
  let s ← p.globals.foldlM staticCell {cells := []}
  let lines := s.cells.map fun (n,v) =>
    let t := if v.kind == .bits then "lbits" else "sail_int"
    (["CREATE(" ++ t ++ ")(&",n,");"],["KILL(" ++ t ++ ")(&",n,");"])
  guard (p.startup == (lines.map Prod.fst).reverse && p.finish == lines.map Prod.snd)
  formals.foldlM (fun st (n,c) => st.declare n c) s

def State.complete (s : State) :=
  s.jump.isNone && s.depth == 0 && s.cells.all (fun (_,a) => a.live && a.first.isSome)

end NiuePay.CarryBody.C
