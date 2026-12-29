import EchoParse

/-! Emit untrusted candidate syntax. Admission compares every constructor
    again with the obligations generated from the checked Core. -/
open Makoto.S1 Schema Raw Full Goal
set_option autoImplicit false
set_option maxRecDepth 8192

private def ty : Ty → String
  | .Int .U8 => "(.Int .U8)"
  | .Int .U16 => "(.Int .U16)"
  | .Int .U32 => "(.Int .U32)"
  | .Int .U64 => "(.Int .U64)"
  | .Int .Usize => "(.Int .Usize)"
  | .MathInt => ".MathInt"
  | .Bool => ".Bool"
  | .Slice (.Int .U8) => "(.Slice (.Int .U8))"
  | .Seq (.Int .U8) => "(.Seq (.Int .U8))"
  | .Option (.Int .U16) => "(.Option (.Int .U16))"
  | _ => "?"

private def label : Label → String
  | .bool b => s!"(.bool {b})"
  | .some => ".some"
  | .none => ".none"
  | _ => "?"

private def op : Goal.Op → String
  | .add => ".add" | .sub => ".sub" | .mul => ".mul"
  | .eq => ".eq" | .ne => ".ne" | .lt => ".lt" | .le => ".le" | .gt => ".gt" | .ge => ".ge"
  | .and => ".and" | .or => ".or" | .imp => ".imp" | .iff => ".iff"
  | _ => "?"

private def arg : Option Nat → String
  | none => "none"
  | some k => s!"(some {k})"

private def term : Term → String
  | .var (.free i t) => s!"(.var (.free {i} {ty t}))"
  | .var (.bound i) => s!"(.var (.bound {i}))"
  | .int i => s!"(.int {i})"
  | .prop b => s!"(.prop {b})"
  | .node t l a => s!"(.node {ty t} {label l} {term a})"
  | .nil => ".nil"
  | .cons a b => s!"(.cons {term a} {term b})"
  | .bin o a b => s!"(.bin {op o} {term a} {term b})"
  | .not a => s!"(.not {term a})"
  | .test b a => s!"(.test {b} {term a})"
  | .all i t a => s!"(.all {i} {ty t} {term a})"
  | .len a => s!"(.len {term a})"
  | .get t a b => s!"(.get {ty t} {term a} {term b})"
  | .set b a i v => s!"(.set {b} {term a} {term i} {term v})"
  | .app i a => s!"(.app {i} {term a})"
  | .pick t k j s a b => s!"(.pick {ty t} {arg k} {arg j} {term s} {term a} {term b})"
  | _ => "?"

private def issue {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def main (args : List String) : IO Unit := do
  let path::rest := args | issue "expected echo.json"
  let i ← match rest with
    | [] => pure 17
    | [index] => match index.toNat? with
      | some i => pure i
      | none => issue "function index"
    | _ => issue "expected one optional function index"
  let some p := EchoModel.decode (← IO.FS.readBinFile path).data.toList | issue "Core"
  let some f := p.fns[i]? | issue "function"
  let some gs := goals p f | issue "goals"
  for g in gs do
    for x in g.binders do IO.println s!"v {x.id} {ty x.ty}"
    for h in g.hyps do IO.println s!"h {term h}"
    IO.println s!"c {term g.claim}"
