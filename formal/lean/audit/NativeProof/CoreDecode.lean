import audit.NativeProof.CoreJson
import audit.NativeProof.RuntimeVerdict

/-! Decode canonical Core into the typed executable language using only the
JSON reader and field definitions below. Unknown executable nodes fail. -/
namespace NativeProof.CoreDecode
open CoreJson CoreExec TypeErasure

private def num : J → Option Nat | .nat n => some n | _ => none
private def str : J → Option String | .str s => some s | _ => none
private def list : J → Option (List J) | .arr xs => some xs | _ => none
private def isNull : J → Bool | .nil => true | _ => false
private def isFalse : J → Bool | .bool false => true | _ => false
private def integerTag : String → Option Ty
  | "U64" => some .word | "Usize" => some .size | "U32" => some .shift | _ => none

private def word (j : J) := ((one j).bind fun (k,v) => if k=="Int" then str v else none) == some "U64"

def type (j : J) : Option Ty := do
  match j with
  | .str "Bool" => return .flag
  | _ =>
    let (k,v) ← one j
    match k with
    | "Int" => integerTag (← str v)
    | "Slice" => guard (word v); return .slice
    | "Array" =>
      let [element,count] ← list v | none
      guard (word element)
      return .array (← num count)
    | _ => none

private def argMode : String → Option Mode
  | "Value" => some .value | "Ref" => some .shared | "RefMut" => some .mutable | _ => none

private def opCode : String → Option Bin
  | "Add" => some .add | "Sub" => some .sub | "Mul" => some .mul | "Div" => some .div
  | "Shr" => some .shr | "BitAnd" => some .mask | "Eq" => some .eq | "Ne" => some .ne
  | "Lt" => some .lt | "Le" => some .le | "Gt" => some .gt | _ => none

def operand (j : J) : Option TOp := do
  let (k,v) ← one j
  match k with
  | "Copy" => return .copy (← num v)
  | "Const" =>
    let (k,c) ← one v
    match k,c with
    | "Bool",.bool b => return .bool b
    | "Int",_ =>
      let t ← integerTag (← str (← field c "ty"))
      let spelling ← str (← field c "value")
      let some (.nat n) := CoreJson.parse spelling | none
      guard (n < 2^(if t == .shift then 32 else 64))
      return .number t n
    | _,_ => none
  | _ => none

def place (j : J) : Option Place := do
  let root ← num (← field j "local")
  match ← list (← field j "proj") with
  | [] => return ⟨root,none⟩
  | [pr] =>
    let ("Index",v) ← one pr | none
    return ⟨root,some (← num v)⟩
  | _ => none

def expr (j : J) : Option TExpr := do
  let (k,v) ← one j
  match k with
  | "Use" => return .use (← operand v)
  | "Binary" => return .binary (← opCode (← str (← field v "op"))) (← operand (← field v "lhs")) (← operand (← field v "rhs"))
  | "Unary" =>
    guard ((← str (← field v "op")) == "Not")
    return .neg (← operand (← field v "arg"))
  | "Len" => return .len (← place v)
  | "Load" => return .load (← place v)
  | "Repeat" => return .repeat (← operand (← field v "elem")) (← num (← field v "len"))
  | "Array" => return .array (← (← list v).mapM operand)
  | _ => none

private def arg (j : J) : Option TArg := do
  let (k,v) ← one j
  if k == "Value" then return .value (← operand v)
  let p ← place v
  guard p.index.isNone
  match k with
  | "Shared" => return .shared p.var
  | "Mut" => return .mutable p.var
  | _ => none

def statement : Nat → J → Option TStmt
  | 0, _ => none
  | depth+1, j => do
    let (k,v) ← one (← field j "kind")
    let ops := fun key => field v key >>= operand
    let loc := fun key => field v key >>= num
    let nested := fun key => do (← list (← field v key)).mapM (statement depth)
    match k with
    | "Let" => return .letv (← loc "dst") (← expr (← field v "rv"))
    | "Assign" => return .assign (← place (← field v "place")) (← ops "src")
    | "BoundsCheck" => return .bounds (← loc "dst") (← ops "index") (← place (← field v "place"))
    | "Return" => return .ret (← ops "value")
    | "If" => return .branch (← ops "cond") (← nested "then_block") (← nested "else_block")
    | "While" => return .loop (← nested "head") (← ops "cond") (← nested "body")
    | "Call" =>
      let ("Fn",id) ← one (← field v "callee") | none
      guard (← list (← field v "ghost_args")).isEmpty
      return .call (← loc "dst") (← num id) (← (← list (← field v "args")).mapM arg)
    | _ => none

private def localType (j : J) : Option Ty := do
  guard (isFalse (← field j "ghost"))
  type (← field j "ty")

private def param (ts : List Ty) (item : J × Nat) : Option (Mode × Ty) := do
  let i ← num (← field item.1 "local")
  guard (i == item.2)
  return (← argMode (← str (← field item.1 "mode")), ← ts[i]?)

def function (j : J) : Option (Option TypedFn) := do
  let q ← field j "name"
  let moduleName ← str (← field q "module")
  let name ← str (← field q "name")
  if moduleName != "main" || !["add_at","add_product","greater","contradiction"].contains name then return none
  guard (isNull (← field j "intrinsic"))
  guard (← list (← field j "effects")).isEmpty
  let ts ← (← list (← field j "locals")).mapM localType
  let params ← (← list (← field j "params")).zipIdx.mapM (param ts)
  let output ← type (← field j "ret")
  let body ← (← list (← field j "body")).mapM (statement 128)
  return some ⟨ts, ⟨params,output⟩,body⟩

def table (root : J) : Option (List (Option TypedFn)) := do
  (← list (← field root "fns")).mapM function

def program (fs : List (Option TypedFn)) (i : Nat) := fs[i]?.join

end NativeProof.CoreDecode
