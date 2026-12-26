/- Recheck the types and whole-buffer loans used by the byte and scratch
   evaluator before erasing declarations. Keep local and function indices.
   Source admission still supplies initialization on all paths, termination
   and the functional contracts. -/
import CoreSource
import DecodeCommon

namespace Windows.Source
open NativeProof.CoreJson Windows.Decode

private inductive Shape where
  | byte | size | flag | optional | slice
  deriving BEq

private def scalar (t : Shape) : Bool := t == .byte || t == .size

private def width : String → Option Shape
  | "U8" => some .byte
  | "Usize" => some .size
  | _ => none

private def slot (j : J) : Option Shape := do
  guard (isFalse (← field j "ghost"))
  let ty ← field j "ty"
  if asString ty == some "Bool" then return .flag
  match ← one ty with
  | ("Int", .str name) => width name
  | ("Option", t) => guard (intTag t == some "U8"); return .optional
  | ("Slice", t) => guard (intTag t == some "U8"); return .slice
  | _ => none

private structure Signature where
  slots : List Shape
  arity : Nat
  io : Bool
  readByte : Bool

private def named (fn : J) (moduleName name : String) : Bool :=
  let q := field fn "name"
  (q >>= (field · "module") >>= asString) == some moduleName &&
    (q >>= (field · "name") >>= asString) == some name

-- Printer declarations occur in the function table even though these
-- programs cannot invoke them. ReadByte alone has executable semantics.
private def builtin (fn : J) (name : String) (locals params : List J) : Option (Option Signature) := do
  let (label, arg) ← match name with
    | "ReadByte" => some ("read_byte", none)
    | "Println" => some ("println", none)
    | "PrintStr" => some ("print_str", none)
    | "PrintBool" => some ("print_bool", some "Bool")
    | "PrintInt" => some ("print_int", some "I64")
    | "PrintUint" => some ("print_uint", some "U64")
    | _ => none
  guard (named fn "@builtin" label && isNull (← field fn "body"))
  match arg with
  | none => guard (locals.isEmpty && params.isEmpty)
  | some kind =>
    let [decl] := locals | none
    let [param] := params | none
    guard (isFalse (← field decl "ghost") && isFalse (← field decl "mutable"))
    guard ((← asNat (← field param "local")) == 0 && asString (← field param "mode") == some "Value")
    let ty ← field decl "ty"
    guard ((if kind == "Bool" then asString ty else intTag ty) == some kind)
  let result ← field fn "ret"
  if name == "ReadByte" then
    guard (intTag (← variant "Option" result) == some "U8")
    return some ⟨[], 0, true, true⟩
  guard (asString result == some "Unit")
  return none

private def signature (fn : J) : Option (Option Signature) := do
  guard (isFalse (← field fn "test"))
  let io ← match ← asArray (← field fn "effects") with
    | [] => some false
    | [.str "Io"] => some true
    | _ => none
  let locals ← asArray (← field fn "locals")
  let params ← asArray (← field fn "params")
  let intrinsic ← field fn "intrinsic"
  if !isNull intrinsic then
    guard io
    return ← builtin fn (← asString intrinsic) locals params
  guard (intTag (← field fn "ret") == some "U8")
  let slots ← locals.mapM slot
  guard (params.length ≤ slots.length)
  for (ty, i) in slots.zipIdx do
    match params[i]? with
    | none => guard (ty != .slice)
    | some p =>
      guard ((← asNat (← field p "local")) == i && isFalse (← field (← locals[i]?) "mutable"))
      match ← asString (← field p "mode") with
      | "Value" => guard (scalar ty)
      | "RefMut" => guard (ty == .slice)
      | _ => none
  return some ⟨slots, params.length, io, false⟩

private def binding (s : Signature) (j : J) : Option (Nat × Shape) := do
  let i ← asNat j
  guard (s.arity ≤ i)
  return (i, ← s.slots[i]?)

private def readOperand (s : Signature) (j : J) : Option (Shape × Atom) := do
  match ← one j with
  | ("Copy", .nat i) =>
    let ty ← s.slots[i]?
    guard (ty != .slice)
    return (ty, .copy i)
  | ("Const", c) =>
    let literal ← variant "Int" c
    let ty ← width (← asString (← field literal "ty"))
    let n ← intVal literal
    guard (0 ≤ n ∧ n < (if ty == .byte then 256 else 2^64))
    return (ty, .lit n.toNat)
  | _ => none

private def readAtom (s : Signature) (expected : Shape) (j : J) : Option Atom := do
  let (ty, a) ← readOperand s j
  guard (ty == expected)
  return a

private def buffer (s : Signature) (j : J) : Option Nat := do
  let .arr [] ← field j "proj" | none
  let i ← asNat (← field j "local")
  guard (s.slots[i]? == some .slice)
  return i

private def indexed (s : Signature) (j : J) : Option (Nat × Nat) := do
  let .arr [p] ← field j "proj" | none
  let buf ← asNat (← field j "local")
  let i ← asNat (← variant "Index" p)
  guard (s.slots[buf]? == some .slice && s.slots[i]? == some .size)
  return (buf, i)

private def operation (dst lhs : Shape) (name : String) : Option Op := do
  match name with
  | "Eq" => guard (dst == .flag && scalar lhs); return .eq
  | "Add" => guard (dst == .byte && lhs == .byte); return .add8
  | "AddWrap" => guard (dst == .byte && lhs == .byte); return .addWrap8
  | "SubWrap" => guard (dst == .byte && lhs == .byte); return .subWrap8
  | "BitAnd" => guard (dst == .byte && lhs == .byte); return .and8
  | "BitOr" => guard (dst == .byte && lhs == .byte); return .or8
  | "BitXor" => guard (dst == .byte && lhs == .byte); return .xor8
  | "Sub" => guard (dst == .size && lhs == .size); return .sub
  | _ => none

private def readRhs (s : Signature) (dst : Shape) (j : J) : Option Rhs := do
  match ← one j with
  | ("Use", v) => guard (scalar dst); return .use (← readAtom s dst v)
  | ("Load", p) =>
    guard (dst == .byte)
    let (buf, i) ← indexed s p
    return .load buf i
  | ("Cast", v) =>
    guard (dst == .byte && isFalse (← field v "wrapping") && asString (← field v "to") == some "U8")
    return .cast8 (← readAtom s .size (← field v "arg"))
  | ("Binary", v) =>
    let (ty, lhs) ← readOperand s (← field v "lhs")
    let op ← operation dst ty (← asString (← field v "op"))
    return .binary op lhs (← readAtom s ty (← field v "rhs"))
  | _ => none

private def readArg (s target : Signature) (item : J × Nat) : Option Arg := do
  let formal ← target.slots[item.2]?
  match formal, ← one item.1 with
  | .slice, ("Mut", p) => return .mut (← buffer s p)
  | .slice, ("Scratch", .nat n) =>
    guard (s.io && 0 < n && n ≤ 64 * 1024 * 1024)
    return .scratch n
  | _, ("Value", a) =>
    guard (scalar formal)
    return .value (← readAtom s formal a)
  | _, _ => none

-- A scratch argument has a fresh identity. A mutable argument instead
-- reborrows an existing root and no other argument may borrow it again.
private def roots (args : List Arg) : List Nat :=
  args.filterMap fun | .mut i => some i | _ => none

private def readCall (fns : List (Option Signature)) (s : Signature) (v : J) : Option Stmt := do
  let (dst, ty) ← binding s (← field v "dst")
  let target ← asNat (← variant "Fn" (← field v "callee"))
  let fn ← fns[target]?.join
  guard (!fn.io || s.io)
  let .arr [] ← field v "ghost_args" | none
  let args ← asArray (← field v "args")
  guard (fn.arity == args.length)
  if fn.readByte then
    guard (ty == .optional)
    return .read dst
  guard (ty == .byte)
  let actual ← args.zipIdx.mapM (readArg s fn)
  guard (roots actual).Nodup
  return .call dst target actual

private def readStmt (fns : List (Option Signature)) (s : Signature) : Nat → J → Option Stmt
  | 0, _ => none
  | fuel+1, j => do
    let (tag, v) ← one (← field j "kind")
    let atomAt := fun ty key => field v key >>= readAtom s ty
    let block := fun node => do (← asArray node).mapM (readStmt fns s fuel)
    match tag with
    | "Let" =>
      let (dst, ty) ← binding s (← field v "dst")
      return .bind dst (← readRhs s ty (← field v "rv"))
    | "Assign" =>
      let (buf, i) ← indexed s (← field v "place")
      return .store buf i (← atomAt .byte "src")
    | "BoundsCheck" =>
      let (dst, ty) ← binding s (← field v "dst")
      guard (ty == .size)
      return .check dst (← buffer s (← field v "place")) (← atomAt .size "index")
    | "Call" => readCall fns s v
    | "If" =>
      return .branch (← atomAt .flag "cond") (← block (← field v "then_block"))
        (← block (← field v "else_block"))
    | "Switch" =>
      let .arr [yes, no] ← field v "arms" | none
      let (binder, .byte) ← binding s (← variant "Some" (← field yes "pattern")) | none
      let .str "None" ← field no "pattern" | none
      return .switch (← atomAt .optional "scrutinee") binder (← block (← field yes "body"))
        (← block (← field no "body"))
    | "Return" => return .ret (← atomAt .byte "value")
    | _ => none


-- Validate index provenance separately from the machine's run-time bounds
-- test. An access needs an earlier check of that very slice, in the same
-- block or an enclosing one. Branch-local checks stay in their arm. The
-- returned list records initialization sites, marking single-site results
-- of calls and bounds checks. A branch may initialize a plain join slot
-- in each arm but may never overwrite a checked index or a call result.
mutual
  private def stmtSites (locals : List J) (checked : List (Nat × Nat)) :
      Stmt → Option (List (Nat × Bool))
    | .check dst _ _ => do
      let l ← locals[dst]?
      guard (isFalse (← field l "mutable"))
      let _ ← asNat (← variant "Temp" (← field l "origin"))
      return [(dst, true)]
    | .bind dst rhs => do
      if let .load buf i := rhs then guard (checked.contains (i, buf))
      return [(dst, false)]
    | .store buf i _ => do
      guard (checked.contains (i, buf))
      return []
    | .call dst _ _ | .read dst => some [(dst, true)]
    | .branch _ yes no => do
      return (← sites locals checked yes) ++ (← sites locals checked no)
    | .switch _ dst yes no => do
      return (dst, false) :: ((← sites locals checked yes) ++ (← sites locals checked no))
    | .ret _ => some []

  private def sites (locals : List J) (checked : List (Nat × Nat)) :
      List Stmt → Option (List (Nat × Bool))
    | [] => some []
    | stmt :: rest => do
      let here ← stmtSites locals checked stmt
      let after := match stmt with
        | .check dst buf _ => (dst, buf) :: checked
        | _ => checked
      return here ++ (← sites locals after rest)
end

private def validSites (locals : List J) (body : List Stmt) : Bool :=
  match sites locals [] body with
  | none => false
  | some bindings =>
    let ids := bindings.map Prod.fst
    bindings.all fun (i, unique) => !unique || ids.count i == 1

private def readFn (fns : List (Option Signature)) (pair : J × Option Signature) :
    Option (Option Fn) := do
  let some s := pair.2 | return none
  if s.readByte then return none
  let body ← (← asArray (← field pair.1 "body")).mapM (readStmt fns s 32)
  guard (validSites (← asArray (← field pair.1 "locals")) body)
  return some ⟨s.slots.length, body⟩

def decode (j : J) : Option Program := do
  let fns ← asArray (← field j "fns")
  let entry ← asNat (← field j "entry")
  let signatures ← fns.mapM signature
  let main ← signatures[entry]?.join
  guard (named (← fns[entry]?) "main" "main" && !main.readByte && main.arity == 0)
  return ⟨← (fns.zip signatures).mapM (readFn signatures), entry⟩

private def sample : Signature := ⟨[.slice, .slice, .size, .byte, .optional], 2, false, false⟩

private def add (rhs : Nat) : J :=
  .obj [("Binary", .obj [("op", .str "AddWrap"), ("lhs", .obj [("Copy", .nat 3)]),
    ("rhs", .obj [("Copy", .nat rhs)])])]

example : (readRhs sample .byte (add 3)).isSome &&
    (readRhs sample .byte (add 2)).isNone && (readRhs sample .size (add 3)).isNone &&
    (readRhs sample .byte (.obj [("Cast", .obj [("arg", .obj [("Copy", .nat 2)]),
      ("to", .str "U8"), ("wrapping", .bool true)])])).isNone &&
    (buffer sample (.obj [("local", .nat 0), ("proj", .arr [.obj [("Index", .nat 1)]])])).isNone := by
  decide +kernel

private def invoke (dst : Nat) (args : List J) : J :=
  .obj [("callee", .obj [("Fn", .nat 0)]), ("dst", .nat dst), ("ghost_args", .arr []),
    ("args", .arr args)]

private def loan (i : Nat) : J :=
  .obj [("Mut", .obj [("local", .nat i), ("proj", .arr [])])]

private def twoScratch : J := invoke 3 [.obj [("Scratch", .nat 4)], .obj [("Scratch", .nat 4)]]
private def reader : Signature := ⟨[], 0, true, true⟩

example : (readCall [some sample] sample (invoke 3 [loan 0, loan 1])).isSome &&
    (readCall [some sample] sample (invoke 3 [loan 1, loan 1])).isNone &&
    (readCall [some sample] sample twoScratch).isNone &&
    (readCall [some sample] {sample with io := true} twoScratch).isSome &&
    (readCall [some reader] sample (invoke 4 [])).isNone &&
    (readCall [some reader] {sample with io := true} (invoke 4 [])).isSome &&
    (readCall [some reader] {sample with io := true} (invoke 3 [])).isNone := by
  decide +kernel

private def slots : List J :=
  [.nil, .nil, .obj [("mutable", .bool false), ("origin", .obj [("Temp", .nat 0)])]]

example : validSites slots [.check 2 0 (.lit 0), .store 0 2 (.lit 7)] &&
    !validSites slots [.check 2 0 (.lit 0), .store 1 2 (.lit 7)] &&
    !validSites slots [.check 2 0 (.lit 0), .bind 2 (.use (.lit 1)), .store 0 2 (.lit 7)] &&
    !validSites slots [.branch (.copy 3) [.check 2 0 (.lit 0)] [], .bind 4 (.load 0 2)] := by
  decide +kernel

end Windows.Source
