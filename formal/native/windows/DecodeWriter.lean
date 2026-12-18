/- Independent executable projection for the seven admitted stdout programs.
   Reconstruct the types before erasing them. Initialization on all paths,
   ghost proofs, termination and Core well-formedness outside this fragment
   remain frontend obligations. -/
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

-- Do not identify Usize with U64 until all type comparisons have succeeded.
private inductive Shape where
  | int (name : String)
  | flag | unit
  | optional (elem : String)
  | slice (elem : String)
  | array (elem : String) (size : Nat)
  deriving BEq

private def Shape.element : Shape → Option String
  | .array e _ | .slice e => some e
  | _ => none

private def Shape.copyable : Shape → Bool
  | .slice _ | .unit => false
  | _ => true

private def intName (ty : J) : Option String := do
  let name ← intTag ty
  let _ ← machine name
  return name

private def readType : J → Option Shape
  | .str "Bool" => some .flag
  | .str "Unit" => some .unit
  | j => do
    match ← one j with
    | ("Int", _) => return .int (← intName j)
    | ("Option", x) => return .optional (← intName x)
    | ("Slice", x) => return .slice (← intName x)
    | ("Array", .arr [x, .nat n]) =>
      guard (n < 2^32)
      return .array (← intName x) n
    | _ => none

private structure Slot where
  ty : Option Shape
  writable : Bool

private structure Signature where
  slots : List Slot
  modes : List String
  result : Shape
  io : Bool
  builtin : Option String

private def Signature.typeAt (s : Signature) (i : Nat) : Option Shape := do
  (← s.slots[i]?).ty

-- Let, BoundsCheck, Switch binders and call results are fresh locals,
-- never overwrites of a parameter (which may be a shared loan).
private def Signature.binding (s : Signature) (j : J) : Option (Nat × Shape) := do
  let i ← asNat j
  guard (s.modes.length ≤ i)
  return (i, ← s.typeAt i)

private def declaration (params : List J) (pair : J × Nat) : Option Slot := do
  let (decl, i) := pair
  let .bool ghost ← field decl "ghost" | none
  let .bool writable ← field decl "mutable" | none
  if ghost then
    guard (params.length ≤ i)
    return ⟨none, false⟩
  let ty ← readType (← field decl "ty")
  match params[i]? with
  | none =>
    guard ty.copyable
    return ⟨some ty, writable⟩
  | some p =>
    guard ((← asNat (← field p "local")) == i && !writable)
    let mode ← asString (← field p "mode")
    match ty with
    | .slice _ => guard (mode == "Ref" || mode == "RefMut")
    | _ => guard (ty.copyable && (mode == "Value" || mode == "RefMut"))
    return ⟨some ty, mode == "RefMut"⟩

private def printSignature : String → Option (String × List Shape)
  | "PrintBool" => some ("print_bool", [.flag])
  | "PrintInt" => some ("print_int", [.int "I64"])
  | "PrintUint" => some ("print_uint", [.int "U64"])
  | "PrintStr" => some ("print_str", [])
  | "Println" => some ("println", [])
  | _ => none

private def named (fn : J) (moduleName name : String) : Bool :=
  let q := field fn "name"
  (q >>= (field · "module") >>= asString) == some moduleName &&
    (q >>= (field · "name") >>= asString) == some name

private def signature (fn : J) : Option (Option Signature) := do
  let .bool test ← field fn "test" | none
  let intrinsic ← field fn "intrinsic"
  if test then
    guard (isNull intrinsic)
    return none
  let io ← match ← asArray (← field fn "effects") with
    | [] => some false
    | [.str "Io"] => some true
    | _ => none
  let result ← readType (← field fn "ret")
  guard (result == .unit || result.copyable)
  let locals ← asArray (← field fn "locals")
  let params ← asArray (← field fn "params")
  guard (params.length ≤ locals.length)
  let modes ← params.mapM fun p => field p "mode" >>= asString
  let slots ← locals.zipIdx.mapM (declaration params)
  if isNull intrinsic then return some ⟨slots, modes, result, io, none⟩
  let name ← asString intrinsic
  let (expected, args) ← printSignature name
  guard (isNull (← field fn "body") && named fn "@builtin" expected && io && result == .unit)
  guard (slots.map (·.ty) == args.map some && modes == List.replicate args.length "Value")
  return some ⟨slots, modes, result, io, some name⟩

private def literal (lit : J) : Option (Shape × Atom) := do
  let name ← asString (← field lit "ty")
  let ty ← machine name
  let n ← intVal lit
  match ty with
  | .u bits => guard (0 ≤ n ∧ n < 2^bits)
  | .i bits => guard (-(2^(bits-1)) ≤ n ∧ n < 2^(bits-1))
  return (.int name, .num n)

private def readOperand (s : Signature) (j : J) : Option (Shape × Atom) := do
  match ← one j with
  | ("Copy", .nat i) =>
    let ty ← s.typeAt i
    guard ty.copyable
    return (ty, .copy i)
  | ("Const", v) =>
    match ← one v with
    | ("Bool", .bool b) => return (.flag, .flag b)
    | ("Int", lit) => literal lit
    | _ => none
  | _ => none

private def atom (s : Signature) (expected : Shape) (j : J) : Option Atom := do
  let (ty, a) ← readOperand s j
  guard (ty == expected)
  return a

private def place (s : Signature) (j : J) : Option (Nat × Option Nat × Shape) := do
  let i ← asNat (← field j "local")
  let ty ← s.typeAt i
  match ← asArray (← field j "proj") with
  | [] => return (i, none, ty)
  | [p] =>
    let index ← asNat (← variant "Index" p)
    guard ((← s.typeAt index) == .int "Usize")
    return (i, some index, .int (← ty.element))
  | _ => none

private def buffer (s : Signature) (j : J) : Option Nat := do
  let (i, none, ty) ← place s j | none
  guard ty.element.isSome
  return i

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

private def expression (s : Signature) (dst : Shape) (j : J) : Option Rhs := do
  if let .str "None" := j then
    let .optional _ := dst | none
    return .use .absent
  match ← one j with
  | ("Use", v) => return .use (← atom s dst v)
  | ("Some", v) =>
    let .optional t := dst | none
    return .someVal (← atom s (.int t) v)
  | ("Load", v) =>
    let (i, index, ty) ← place s v
    guard (ty == dst && ty.copyable)
    return .load i index
  | ("Len", v) =>
    guard (dst == .int "Usize")
    return .len (← buffer s v)
  | ("Array", .arr vs) =>
    let .array t n := dst | none
    guard (vs.length == n)
    return .array (← vs.mapM (atom s (.int t)))
  | ("Repeat", v) =>
    let .array t n := dst | none
    guard ((← asNat (← field v "len")) == n)
    return .repeatVal n (← atom s (.int t) (← field v "elem"))
  | ("Cast", v) =>
    let to ← asString (← field v "to")
    guard (isFalse (← field v "wrapping") && dst == .int to)
    let (.int _, a) ← readOperand s (← field v "arg") | none
    return .cast (← machine to) a
  | ("Binary", v) =>
    let op ← operator (← asString (← field v "op"))
    let (.int t, x) ← readOperand s (← field v "lhs") | none
    let ty ← machine t
    let result := match op with | .eq | .lt | .gt => Shape.flag | _ => .int t
    guard (dst == result)
    match op with
    | .band | .bor | .bxor | .shl | .shr =>
      let .u _ := ty | none
    | _ => pure ()
    let right := match op with | .shl | .shr => "U32" | _ => t
    return .binary op ty x (← atom s (.int right) (← field v "rhs"))
  | _ => none

private def printCall (s : Signature) (name : String) (args : List J) : Option Stmt := do
  if name == "Println" then
    guard args.isEmpty
    return .bytes [10]
  let [arg] := args | none
  let value ← variant "Value" arg
  match name with
  | "PrintBool" => return .print .boolean (← atom s .flag value)
  | "PrintInt" => return .print .signed (← atom s (.int "I64") value)
  | "PrintUint" => return .print .unsigned (← atom s (.int "U64") value)
  | "PrintStr" =>
    let bytes ← asArray (← variant "Bytes" (← variant "Const" value))
    let data ← bytes.mapM asNat
    guard (data.all (· < 256))
    return .bytes data
  | _ => none

private def argumentOf (s target : Signature) (pair : J × Nat) : Option Arg := do
  let (item, k) := pair
  let formal ← target.typeAt k
  let mode ← target.modes[k]?
  let (tag, v) ← one item
  if mode == "Value" then
    guard (tag == "Value")
    return .value (← atom s formal v)
  let (i, none, ty) ← place s v | none
  match formal with
  | .slice t => guard (ty.element == some t)
  | _ => guard (ty == formal)
  match mode, tag with
  | "Ref", "Shared" => return .shared i
  | "RefMut", "Mut" => guard (← s.slots[i]?).writable; return .mut i
  | _, _ => none

private def call (fns : List (Option Signature)) (s : Signature) (v : J) : Option Stmt := do
  let i ← asNat (← variant "Fn" (← field v "callee"))
  let target ← fns[i]?.join
  guard (!target.io || s.io)
  guard (← asArray (← field v "ghost_args")).isEmpty
  let args ← asArray (← field v "args")
  let dst ← field v "dst"
  let out ← if isNull dst then do
      guard (target.result == .unit)
      pure none
    else do
      let (k, ty) ← s.binding dst
      guard (target.result == ty)
      pure (some k)
  if let some name := target.builtin then return ← printCall s name args
  guard (args.length == target.modes.length)
  let actual ← args.zipIdx.mapM (argumentOf s target)
  return .call out i actual

private def statement (fns : List (Option Signature)) (s : Signature) (block : J → Option (List Stmt))
    (j : J) : Option (Option Stmt) := do
  let (tag, v) ← one (← field j "kind")
  match tag with
  | "Ghost" =>
    let (kind, payload) ← one v
    match kind with
    | "Let" =>
      let i ← asNat (← field payload "dst")
      let _ ← field payload "value"
      guard (← s.slots[i]?).ty.isNone
      return none
    | "LemmaCall" =>
      let _ ← asNat (← field payload "lemma")
      let _ ← asArray (← field payload "args")
      return none
    | _ => none
  | "Let" =>
    let (dst, ty) ← s.binding (← field v "dst")
    return some (.bind dst (← expression s ty (← field v "rv")))
  | "BoundsCheck" =>
    let (dst, ty) ← s.binding (← field v "dst")
    guard (ty == .int "Usize")
    let buf ← buffer s (← field v "place")
    return some (.check dst buf (← atom s ty (← field v "index")))
  | "Assign" =>
    let (i, index, ty) ← place s (← field v "place")
    guard ((← s.slots[i]?).writable && ty.copyable)
    return some (.assign i index (← atom s ty (← field v "src")))
  | "Call" => return some (← call fns s v)
  | "If" =>
    let cond ← atom s .flag (← field v "cond")
    return some (.branch cond (← block (← field v "then_block")) (← block (← field v "else_block")))
  | "While" =>
    let cond ← atom s .flag (← field v "cond")
    return some (.loop (← block (← field v "head")) cond (← block (← field v "body")))
  | "Switch" =>
    let [yes, no] ← asArray (← field v "arms") | none
    let (binder, .int t) ← s.binding (← variant "Some" (← field yes "pattern")) | none
    guard ((← asString (← field no "pattern")) == "None")
    let arg ← atom s (.optional t) (← field v "scrutinee")
    return some (.switch arg binder (← block (← field yes "body")) (← block (← field no "body")))
  | "Return" =>
    let value ← field v "value"
    if isNull value then
      guard (s.result == .unit)
      return some (.ret .unit)
    return some (.ret (← atom s s.result value))
  | _ => none

private def statements (fns : List (Option Signature)) (s : Signature) : Nat → J → Option (List Stmt)
  | 0, _ => none
  | depth + 1, j => do
    (← asArray j).filterMapM (statement fns s (statements fns s depth))

private def functionOf (fns : List (Option Signature)) (pair : J × Option Signature) :
    Option (Option Fn) := do
  let some s := pair.2 | return none
  if s.builtin.isSome then return none
  return some ⟨s.slots.length, ← statements fns s 32 (← field pair.1 "body")⟩

private def project (j : J) : Option Program := do
  let fns ← asArray (← field j "fns")
  let entry ← asNat (← field j "entry")
  let signatures ← fns.mapM signature
  let main ← signatures[entry]?.join
  guard (named (← fns[entry]?) "main" "main" && main.builtin.isNone && main.modes.isEmpty)
  guard (main.result == .unit || main.result == .int "U8")
  return ⟨← (fns.zip signatures).mapM (functionOf signatures), entry⟩

-- Exclusive loans remove the caller's slot while the callee runs. Prove
-- equivalence to the snapshot implementation even if the callee takes
-- several loans, mixes copies and borrows, or fails to return a value.
private def access (root : Nat) : Arg → Bool
  | .mut i | .shared i | .value (.copy i) => i == root
  | _ => false

private def exclusive (root : Nat) : Arg → Bool
  | .mut i => i == root
  | _ => false

private def conflict (a : Arg) (rest : List Arg) : Bool :=
  match a with
  | .mut i => rest.any (access i)
  | .shared i | .value (.copy i) => rest.any (exclusive i)
  | _ => false

private def disjoint : List Arg → Bool
  | [] => true
  | a :: rest => !conflict a rest && disjoint rest

mutual
  private def statementCalls : Stmt → List (List Arg)
    | .call _ _ args => [args]
    | .branch _ x y | .switch _ _ x y | .loop x _ y => blockCalls x ++ blockCalls y
    | _ => []

  private def blockCalls : List Stmt → List (List Arg)
    | [] => []
    | x :: xs => statementCalls x ++ blockCalls xs
end

def Program.calls (p : Program) : List (List Arg) :=
  p.functions.flatMap fun
    | some fn => blockCalls fn.body
    | none => []

def decode (j : J) : Option Program := do
  let p ← project j
  guard (p.calls.all disjoint)
  return p

private def takeRoot (f : Frame) : Arg → Frame
  | .mut i => f.set i none
  | _ => f

private def suspended (f : Frame) : List Arg → Frame
  | [] => f
  | a :: rest => suspended (takeRoot f a) rest

def borrow (f : Frame) : List Arg → Option (List Value × Frame)
  | [] => some ([], f)
  | a :: rest => do
    let v ← argument f a
    let (tail, saved) ← borrow (takeRoot f a) rest
    return (v :: tail, saved)

private theorem read_other (root : Nat) (args : List Arg) (f : Frame)
    (h : args.any (access root) = false) :
    args.mapM (argument (f.set root none)) = args.mapM (argument f) := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    have same : argument (f.set root none) a = argument f a := by
      have neq := h.1
      cases a with
      | value v =>
        cases v with
        | copy i =>
          have diff : root ≠ i := Ne.symm (by simpa [access] using neq)
          simp [argument, operand, get, List.getElem?_set_ne diff]
        | _ => rfl
      | «mut» i | shared i =>
        have diff : root ≠ i := Ne.symm (by simpa [access] using neq)
        simp [argument, get, List.getElem?_set_ne diff]
    rw [List.mapM_cons, List.mapM_cons, same, ih h.2]

private theorem borrow_eq (f : Frame) (args : List Arg) (h : disjoint args = true) :
    borrow f args = (args.mapM (argument f)).map fun vs => (vs, suspended f args) := by
  induction args generalizing f with
  | nil => rfl
  | cons a rest ih =>
    simp only [disjoint, Bool.and_eq_true, Bool.not_eq_true'] at h
    have next : rest.mapM (argument (takeRoot f a)) = rest.mapM (argument f) := by
      cases a with
      | «mut» i => exact read_other i rest f h.1
      | _ => rfl
    rw [borrow, ih _ h.2, next, List.mapM_cons, suspended]
    cases argument f a <;> cases rest.mapM (argument f) <;> rfl

private theorem suspended_length (f : Frame) (args : List Arg) :
    (suspended f args).length = f.length := by
  induction args generalizing f with
  | nil => rfl
  | cons a rest ih =>
    rw [suspended, ih]
    cases a <;> simp [takeRoot]

private theorem suspended_unborrowed (f : Frame) (args : List Arg) (i : Nat)
    (h : args.any (exclusive i) = false) :
    (suspended f args)[i]? = f[i]? := by
  induction args generalizing f with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rw [suspended, ih _ h.2]
    cases a with
    | «mut» j =>
      have neq : j ≠ i := by simpa [exclusive] using h.1
      exact List.getElem?_set_ne neq
    | _ => rfl

private theorem restore_ignores (after x y : Frame) (start : Nat) (args : List Arg)
    (size : x.length = y.length)
    (equal : ∀ i, args.any (exclusive i) = false → x[i]? = y[i]?) :
    restore after x start args = restore after y start args := by
  induction args generalizing x y start with
  | nil =>
    have eq : x = y := List.ext_getElem? (fun i => equal i rfl)
    rw [eq]
  | cons a rest ih =>
    cases a with
    | value _ | shared _ =>
      simp only [restore]
      exact ih _ _ _ size (fun i h => equal i h)
    | «mut» j =>
      rw [restore, restore]
      cases get after start with
      | none => rfl
      | some v =>
        by_cases valid : j < x.length
        · have valid' := size ▸ valid
          simp only [Option.bind_eq_bind, Option.bind_some, set, valid, valid', guard, pure, if_true]
          apply ih
          · simpa using size
          intro i h
          by_cases e : j = i
          · subst i
            rw [List.getElem?_set_self valid, List.getElem?_set_self valid']
          · rw [List.getElem?_set_ne e, List.getElem?_set_ne e]
            exact equal i (by simp [exclusive, h, e])
        · have invalid : ¬ j < y.length := by rwa [← size]
          simp [set, valid, invalid, guard]
          rfl

private theorem restore_suspended (after f : Frame) (start : Nat) (args : List Arg) :
    restore after (suspended f args) start args = restore after f start args :=
  restore_ignores _ _ _ _ _ (suspended_length f args) (suspended_unborrowed f args)

-- A call may take its exclusive arguments out of the frame one by one,
-- as in the interpreter, instead of copying them out of a snapshot.
-- The equality includes the callee's output, write-back and continuation.
theorem decode_call_execution {j : J} {p : Program} (decoded : decode j = some p)
    {args : List Arg} (site : args ∈ p.calls) (fuel : Nat) (dst : Option Nat)
    (callee : Nat) (rest : List Stmt) (f : Frame) (out : List Nat) :
    execute p (fuel+1) (.call dst callee args :: rest) f out = (do
      let fn ← p.functions[callee]?.join
      let (params, saved) ← borrow f args
      guard (params.length ≤ fn.localCount)
      let frame := params.map some ++ List.replicate (fn.localCount - params.length) none
      let (v, after, output) ← execute p fuel fn.body frame out
      let caller ← restore after saved 0 args
      let caller ← match dst with
        | none => some caller
        | some i => set caller i v
      execute p fuel rest caller output) := by
  unfold decode at decoded
  obtain ⟨candidate, _, valid⟩ := Option.bind_eq_some_iff.mp decoded
  by_cases ok : candidate.calls.all disjoint = true
  · have eq : candidate = p := by simpa [guard, ok] using valid
    subst candidate
    have h := List.all_eq_true.mp ok args site
    rw [execute, borrow_eq f args h]
    cases p.functions[callee]?.join <;> cases args.mapM (argument f) <;>
      cases dst <;> simp [restore_suspended]
  · simp [guard, ok] at valid
    contradiction

-- Check refusals in the kernel, independently of the Python producer.
private def sample : Signature :=
  ⟨[⟨some (.int "U8"), false⟩, ⟨some (.int "U16"), true⟩,
    ⟨some (.int "U32"), false⟩, ⟨none, false⟩], ["Value"], .unit, false, none⟩

private def ghostLet (dst : Nat) : J :=
  .obj [("kind", .obj [("Ghost", .obj [("Let", .obj [("dst", .nat dst), ("value", .nil)])])])]

example : statements [] sample 1 (.arr [.obj [("kind", .obj [("Unreachable", .nil)])]]) = none := rfl
example : statements [] sample 1 (.arr [ghostLet 0]) = none := rfl
example : statements [] sample 1 (.arr [ghostLet 3]) = some [] := rfl

private def shift (rhs : Nat) : J :=
  .obj [("Binary", .obj [("op", .str "Shr"), ("lhs", .obj [("Copy", .nat 0)]),
    ("rhs", .obj [("Copy", .nat rhs)])])]

example : (expression sample (.int "U8") (shift 2)).isSome &&
    (expression sample (.int "U8") (shift 1)).isNone &&
    (expression sample (.int "U16") (shift 2)).isNone &&
    (readOperand sample (.obj [("Copy", .nat 3)])).isNone &&
    (literal (.obj [("ty", .str "U8"), ("value", .str "256")])).isNone &&
    (literal (.obj [("ty", .str "I32"), ("value", .str "-2147483649")])).isNone &&
    (literal (.obj [("ty", .str "I32"), ("value", .str "-2147483648")])).isSome := by
  decide +kernel

private def write (i : Nat) : J :=
  .obj [("kind", .obj [("Assign", .obj [
    ("place", .obj [("local", .nat i), ("proj", .arr [])]),
    ("src", .obj [("Copy", .nat i)])])])]

example : (statements [] sample 1 (.arr [write 0])).isNone &&
    (statements [] sample 1 (.arr [write 1])).isSome &&
    !disjoint [.mut 0, .mut 0] && !disjoint [.value (.copy 0), .mut 0] &&
    !disjoint [.mut 0, .value (.copy 0)] && !disjoint [.shared 0, .mut 0] &&
    disjoint [.shared 0, .value (.copy 0), .mut 1] := by decide +kernel

-- Without the loan check the snapshot evaluator would keep reading a
-- slot that the interpreter has removed. Check even a nested call site.
private def overlap : List Arg := [.mut 0, .value (.copy 0)]

private def hiddenCall : Stmt :=
  .loop [] (.flag false) [.branch (.flag false) [] [.call none 0 overlap]]

example : (overlap.mapM (argument [some (.num 1)])).isSome &&
    (borrow [some (.num 1)] overlap).isNone &&
    !(statementCalls hiddenCall).all disjoint := by decide +kernel

private def invoke : J :=
  .obj [("callee", .obj [("Fn", .nat 0)]), ("dst", .nil), ("ghost_args", .arr []), ("args", .arr [])]

private def newline : Signature := ⟨[], [], .unit, true, some "Println"⟩

example : (call [none] sample invoke).isNone && (call [some newline] sample invoke).isNone &&
    (call [some newline] { sample with io := true } invoke).isSome &&
    (call [some ⟨[], [], .int "U8", false, none⟩] sample invoke).isNone := by decide +kernel

end Windows.Writer
