/- Read the executable part of the admitted byte and scratch-buffer programs.
   The frontend establishes typing and disjoint loans. Check the widths used
   by arithmetic here, and preserve all function and local numbers. -/
import CoreSource
import DecodeCommon

namespace Windows.Source
open NativeProof.CoreJson Windows.Decode

private def readAtom (j : J) : Option Atom := do
  match ← one j with
  | ("Copy", .nat i) => return .copy i
  | ("Const", c) =>
    let literal ← variant "Int" c
    let ty ← asString (← field literal "ty")
    let n ← intVal literal
    guard (0 ≤ n ∧ ((ty = "U8" ∧ n < 256) ∨ (ty = "Usize" ∧ n < 2^64)))
    return .lit n.toNat
  | _ => none

private def buffer (j : J) : Option Nat := do
  let .arr [] ← field j "proj" | none
  asNat (← field j "local")

private def indexed (j : J) : Option (Nat × Nat) := do
  let .arr [p] ← field j "proj" | none
  return (← asNat (← field j "local"), ← asNat (← variant "Index" p))

private def operation (dst : J) (name : String) : Option Op := do
  match name with
  | "Eq" => guard (asString dst == some "Bool"); return .eq
  | "Add" => guard (intTag dst == some "U8"); return .add8
  | "AddWrap" => guard (intTag dst == some "U8"); return .addWrap8
  | "SubWrap" => guard (intTag dst == some "U8"); return .subWrap8
  | "Sub" => guard (intTag dst == some "Usize"); return .sub
  | _ => none

private def readRhs (dst j : J) : Option Rhs := do
  match ← one j with
  | ("Use", v) => return .use (← readAtom v)
  | ("Load", p) =>
    let (buf, i) ← indexed p
    return .load buf i
  | ("Cast", v) =>
    guard (isFalse (← field v "wrapping") && asString (← field v "to") == some "U8")
    return .cast8 (← readAtom (← field v "arg"))
  | ("Binary", v) =>
    let op ← operation dst (← asString (← field v "op"))
    return .binary op (← readAtom (← field v "lhs")) (← readAtom (← field v "rhs"))
  | _ => none

private def readArg (item : J × J) : Option Arg := do
  match ← asString (← field item.1 "mode"), ← one item.2 with
  | "Value", ("Value", a) => return .value (← readAtom a)
  | "RefMut", ("Mut", p) => return .mut (← buffer p)
  | "RefMut", ("Scratch", .nat n) =>
    guard (0 < n ∧ n ≤ 64 * 1024 * 1024)
    return .scratch n
  | _, _ => none

private def readCall (fns : List J) (v : J) : Option Stmt := do
  let dst ← asNat (← field v "dst")
  let target ← asNat (← variant "Fn" (← field v "callee"))
  let fn ← fns[target]?
  let .arr [] ← field v "ghost_args" | none
  let args ← asArray (← field v "args")
  let params ← asArray (← field fn "params")
  guard (params.length == args.length)
  match ← field fn "intrinsic" with
  | .str "ReadByte" => guard args.isEmpty; return .read dst
  | .nil => return .call dst target (← (params.zip args).mapM readArg)
  | _ => none

private def readStmt (fns locals : List J) : Nat → J → Option Stmt
  | 0, _ => none
  | fuel+1, j => do
    let (tag, v) ← one (← field j "kind")
    let atomAt := fun key => field v key >>= readAtom
    let block := fun node => do (← asArray node).mapM (readStmt fns locals fuel)
    match tag with
    | "Let" =>
      let dst ← asNat (← field v "dst")
      let ty ← field (← locals[dst]?) "ty"
      return .bind dst (← readRhs ty (← field v "rv"))
    | "Assign" =>
      let (buf, i) ← indexed (← field v "place")
      return .store buf i (← atomAt "src")
    | "BoundsCheck" =>
      let dst ← asNat (← field v "dst")
      return .check dst (← buffer (← field v "place")) (← atomAt "index")
    | "Call" => readCall fns v
    | "If" =>
      return .branch (← atomAt "cond") (← block (← field v "then_block"))
        (← block (← field v "else_block"))
    | "Switch" =>
      let .arr [yes, no] ← field v "arms" | none
      let binder ← asNat (← variant "Some" (← field yes "pattern"))
      let .str "None" ← field no "pattern" | none
      return .switch (← atomAt "scrutinee") binder (← block (← field yes "body"))
        (← block (← field no "body"))
    | "Return" => return .ret (← atomAt "value")
    | _ => none

-- The evaluator initializes the first locals from the call arguments,
-- including mutable slice handles. No other local may hold a slice.
private def validSlot (params : List J) (slot : J × Nat) : Bool := Id.run do
  let (decl, i) := slot
  let some (.bool false) := field decl "ghost" | return false
  let some ty := field decl "ty" | return false
  let scalar := [some "U8", some "Usize"].contains (intTag ty)
  match params[i]? with
  | none =>
    return scalar || asString ty == some "Bool" || (variant "Option" ty >>= intTag) == some "U8"
  | some p =>
    if (field p "local" >>= asNat) != some i then return false
    match field p "mode" with
    | some (.str "Value") => return scalar
    | some (.str "RefMut") => return (variant "Slice" ty >>= intTag) == some "U8"
    | _ => return false

private def readFn (fns : List J) (fn : J) : Option (Option Fn) := do
  guard (isFalse (← field fn "test"))
  let intrinsic ← field fn "intrinsic"
  let body ← field fn "body"
  if !isNull intrinsic then
    let name ← asString intrinsic
    guard (isNull body && ["PrintInt", "PrintUint", "PrintBool", "PrintStr",
      "Println", "ReadByte"].contains name)
    return none
  guard (intTag (← field fn "ret") == some "U8")
  let locals ← asArray (← field fn "locals")
  let params ← asArray (← field fn "params")
  guard (params.length ≤ locals.length && locals.zipIdx.all (validSlot params))
  return some ⟨locals.length, ← (← asArray body).mapM (readStmt fns locals 32)⟩

def decode (j : J) : Option Program := do
  let fns ← asArray (← field j "fns")
  let entry ← asNat (← field j "entry")
  let main ← fns[entry]?
  guard (isNull (← field main "intrinsic"))
  let .arr [] ← field main "params" | none
  return ⟨← fns.mapM (readFn fns), entry⟩

-- Changed widths, unchecked casts and projected reborrows must not enter
-- the semantics of byte arithmetic or whole-buffer mutable arguments.
example : (operation (.obj [("Int", .str "Usize")]) "AddWrap").isNone &&
    (readRhs (.obj [("Int", .str "U8")]) (.obj [("Cast", .obj [("arg", .obj [("Copy", .nat 0)]),
      ("to", .str "U8"), ("wrapping", .bool true)])])).isNone &&
    (buffer (.obj [("local", .nat 0), ("proj", .arr [.obj [("Index", .nat 1)]])])).isNone := by
  decide +kernel

end Windows.Source
