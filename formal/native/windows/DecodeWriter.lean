/- Independent executable projection for the seven admitted stdout programs.
   The frontend supplies type correctness and disjoint loans. Read the width
   of each arithmetic operation from the actual left operand, preserve local
   and function indices, and erase only ghost statements and test bodies. -/
import CoreWriter
import DecodeCommon

namespace Windows.Writer
open NativeProof.CoreJson Windows.Decode

private def machine : String → Option Ty
  | "U8" => some (.u 8)
  | "U16" => some (.u 16)
  | "U32" => some (.u 32)
  | "U64" | "Usize" => some (.u 64)
  | "I32" => some (.i 32)
  | "I64" => some (.i 64)
  | _ => none

private def operator : String → Option Op
  | "Add" => some .add
  | "Sub" => some .sub
  | "Div" => some .div
  | "Rem" => some .rem
  | "Eq" => some .eq
  | "Gt" => some .gt
  | "Lt" => some .lt
  | "BitAnd" => some .band
  | "BitOr" => some .bor
  | "BitXor" => some .bxor
  | "Shl" => some .shl
  | "Shr" => some .shr
  | _ => none

private def slot (locals : List J) (j : J) : Option Nat := do
  let i ← asNat j
  guard (isFalse (← field (← locals[i]?) "ghost"))
  return i

private def atom (locals : List J) (j : J) : Option Atom := do
  let (tag, v) ← one j
  match tag with
  | "Copy" => return .copy (← slot locals v)
  | "Const" =>
    let (kind, lit) ← one v
    match kind, lit with
    | "Bool", .bool b => return .flag b
    | "Int", _ =>
      let _ ← machine (← asString (← field lit "ty"))
      return .num (← intVal lit)
    | _, _ => none
  | _ => none

private def arithmeticType (locals : List J) (j : J) : Option Ty := do
  let (tag, v) ← one j
  match tag with
  | "Copy" =>
    let i ← slot locals v
    machine (← intTag (← field (← locals[i]?) "ty"))
  | "Const" => machine (← asString (← field (← variant "Int" v) "ty"))
  | _ => none

private def place (locals : List J) (j : J) : Option (Nat × Option Nat) := do
  let i ← slot locals (← field j "local")
  match ← asArray (← field j "proj") with
  | [] => return (i, none)
  | [p] => return (i, some (← slot locals (← variant "Index" p)))
  | _ => none

private def whole (locals : List J) (j : J) : Option Nat := do
  let (i, none) ← place locals j | none
  return i

private def expression (locals : List J) (j : J) : Option Rhs := do
  if let .str "None" := j then return .use .absent
  let (tag, v) ← one j
  match tag with
  | "Use" => return .use (← atom locals v)
  | "Some" => return .someVal (← atom locals v)
  | "Load" =>
    let (i, index) ← place locals v
    return .load i index
  | "Len" => return .len (← whole locals v)
  | "Array" => return .array (← (← asArray v).mapM (atom locals))
  | "Repeat" =>
    return .repeatVal (← asNat (← field v "len")) (← atom locals (← field v "elem"))
  | "Cast" =>
    guard (isFalse (← field v "wrapping"))
    return .cast (← machine (← asString (← field v "to"))) (← atom locals (← field v "arg"))
  | "Binary" =>
    let op ← operator (← asString (← field v "op"))
    let left ← field v "lhs"
    let ty ← arithmeticType locals left
    return .binary op ty (← atom locals left) (← atom locals (← field v "rhs"))
  | _ => none

private def printCall (locals : List J) (name : String) (args : List J) : Option Stmt := do
  if name == "Println" then
    guard args.isEmpty
    return .bytes [10]
  let [arg] := args | none
  let value ← variant "Value" arg
  match name with
  | "PrintBool" => return .print .boolean (← atom locals value)
  | "PrintInt" => return .print .signed (← atom locals value)
  | "PrintUint" => return .print .unsigned (← atom locals value)
  | "PrintStr" =>
    let bytes ← asArray (← variant "Bytes" (← variant "Const" value))
    let data ← bytes.mapM asNat
    guard (data.all (· < 256))
    return .bytes data
  | _ => none

private def argumentOf (locals : List J) (pair : J × J) : Option Arg := do
  let mode ← asString (← field pair.1 "mode")
  let (tag, v) ← one pair.2
  match mode, tag with
  | "Value", "Value" => return .value (← atom locals v)
  | "Ref", "Shared" => return .shared (← whole locals v)
  | "RefMut", "Mut" => return .mut (← whole locals v)
  | _, _ => none

private def call (fns locals : List J) (v : J) : Option Stmt := do
  let i ← asNat (← variant "Fn" (← field v "callee"))
  let fn ← fns[i]?
  guard (isFalse (← field fn "test"))
  guard (← asArray (← field v "ghost_args")).isEmpty
  let args ← asArray (← field v "args")
  let dst ← field v "dst"
  let intrinsic ← field fn "intrinsic"
  if !isNull intrinsic then
    guard (isNull dst)
    return ← printCall locals (← asString intrinsic) args
  let params ← asArray (← field fn "params")
  guard (args.length == params.length)
  let target ← if isNull dst then some none else some <$> slot locals dst
  return .call target i (← (params.zip args).mapM (argumentOf locals))

private def statement (fns locals : List J) (block : J → Option (List Stmt))
    (j : J) : Option (Option Stmt) := do
  let (tag, v) ← one (← field j "kind")
  match tag with
  | "Ghost" =>
    let (kind, payload) ← one v
    match kind with
    | "Let" =>
      let i ← asNat (← field payload "dst")
      let _ ← field payload "value"
      guard (isTrue (← field (← locals[i]?) "ghost"))
      return none
    | "LemmaCall" =>
      let _ ← asNat (← field payload "lemma")
      let _ ← asArray (← field payload "args")
      return none
    | _ => none
  | "Let" =>
    return some (.bind (← slot locals (← field v "dst")) (← expression locals (← field v "rv")))
  | "BoundsCheck" =>
    let dst ← slot locals (← field v "dst")
    let buf ← whole locals (← field v "place")
    return some (.check dst buf (← atom locals (← field v "index")))
  | "Assign" =>
    let (i, index) ← place locals (← field v "place")
    return some (.assign i index (← atom locals (← field v "src")))
  | "Call" => return some (← call fns locals v)
  | "If" =>
    let cond ← atom locals (← field v "cond")
    return some (.branch cond (← block (← field v "then_block")) (← block (← field v "else_block")))
  | "While" =>
    let cond ← atom locals (← field v "cond")
    return some (.loop (← block (← field v "head")) cond (← block (← field v "body")))
  | "Switch" =>
    let [yes, no] ← asArray (← field v "arms") | none
    let binder ← slot locals (← variant "Some" (← field yes "pattern"))
    guard ((← asString (← field no "pattern")) == "None")
    let arg ← atom locals (← field v "scrutinee")
    return some (.switch arg binder (← block (← field yes "body")) (← block (← field no "body")))
  | "Return" =>
    let value ← field v "value"
    if isNull value then return some (.ret .unit)
    return some (.ret (← atom locals value))
  | _ => none

private def statements (fns locals : List J) : Nat → J → Option (List Stmt)
  | 0, _ => none
  | depth + 1, j => do
    (← asArray j).filterMapM (statement fns locals (statements fns locals depth))

private def functionOf (fns : List J) (fn : J) : Option (Option Fn) := do
  let .bool test ← field fn "test" | none
  let intrinsic ← field fn "intrinsic"
  if test then
    guard (isNull intrinsic)
    return none
  if !isNull intrinsic then
    guard (isNull (← field fn "body"))
    guard (["PrintBool", "PrintInt", "PrintUint", "PrintStr", "Println"].contains (← asString intrinsic))
    return none
  let locals ← asArray (← field fn "locals")
  let params ← asArray (← field fn "params")
  for (param, index) in params.zipIdx do
    guard ((← slot locals (← field param "local")) == index)
  return some ⟨locals.length, ← statements fns locals 32 (← field fn "body")⟩

def decode (j : J) : Option Program := do
  let fns ← asArray (← field j "fns")
  let entry ← asNat (← field j "entry")
  let main ← fns[entry]?
  guard (← asArray (← field main "params")).isEmpty
  let functions ← fns.mapM (functionOf fns)
  guard (← functions[entry]?).isSome
  return ⟨functions, entry⟩

-- An unrecognized statement must fail the whole block. Only an explicit
-- ghost statement may be erased, and its destination must be ghost.
example : statements [] [] 1 (.arr [.obj [("kind", .obj [("Unreachable", .nil)])]]) = none := rfl

private def ghostLet : J :=
  .obj [("kind", .obj [("Ghost", .obj [("Let", .obj [("dst", .nat 0), ("value", .nil)])])])]

example : statements [] [.obj [("ghost", .bool false)]] 1 (.arr [ghostLet]) = none := rfl
example : statements [] [.obj [("ghost", .bool true)]] 1 (.arr [ghostLet]) = some [] := rfl

-- A shared loan cannot stand in for a mutable argument. A call to a test
-- function cannot be treated as an ordinary call or an intrinsic.
example : argumentOf [.obj [("ghost", .bool false)]]
    (.obj [("mode", .str "RefMut")],
     .obj [("Shared", .obj [("local", .nat 0), ("proj", .arr [])])]) = none := rfl

example : call [.obj [("test", .bool true), ("intrinsic", .nil), ("params", .arr [])]] []
    (.obj [("callee", .obj [("Fn", .nat 0)]), ("dst", .nil),
      ("ghost_args", .arr []), ("args", .arr [])]) = none := rfl

end Windows.Writer
