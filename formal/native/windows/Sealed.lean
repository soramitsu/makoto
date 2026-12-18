/-
A two-sided description of a restricted Makoto interface. Each constructor
produces both a source spelling and a typed Core term. The kernel compares
the two projections with the actual sealed text and the decoded release.
The description is independent of the compiler's parser and goal generator.
-/
import CoreBytes
import DecodeCommon

namespace Windows.Sealed

open NativeProof.CoreJson Windows.Decode

def tag (key : String) (x : J) : J := .obj [(key, x)]

-- Keep spellings as lists of UTF-8 bytes. Reducing a long chain of
-- String.append inside the kernel repeatedly constructs validity proofs.
structure Text where
  data : List Nat
  deriving BEq

def text (s : String) : Text := ⟨s.toUTF8.data.toList.map UInt8.toNat⟩
instance : Coe String Text := ⟨text⟩
instance : Append Text := ⟨fun a b => ⟨a.data ++ b.data⟩⟩
instance : HAppend String Text Text := ⟨fun a b => text a ++ b⟩
instance : HAppend Text String Text := ⟨fun a b => a ++ text b⟩

def Text.join (xs : List Text) : Text := ⟨(xs.map Text.data).flatten⟩
def Text.intercalate (s : String) (xs : List Text) : Text :=
  ⟨List.intercalate (text s).data (xs.map Text.data)⟩

structure Term where
  text : Text
  core : J

def word (name : String) : Term := ⟨name.toLower, tag "Int" (.str name)⟩
def u8 := word "U8"
def u16 := word "U16"
def u32 := word "U32"
def u64 := word "U64"
def i32 := word "I32"
def size := word "Usize"
def math : Term := ⟨"int", .str "MathInt"⟩
def boolean : Term := ⟨"bool", .str "Bool"⟩
def unit : Term := ⟨"", .str "Unit"⟩
def option (t : Term) : Term := ⟨"Option<" ++ t.text ++ ">", tag "Option" t.core⟩
def seqTy (t : Term) : Term := ⟨"Seq<" ++ t.text ++ ">", tag "Seq" t.core⟩
def slice (t : Term) : Term := ⟨"[" ++ t.text ++ "]", tag "Slice" t.core⟩
def bytes : Term := ⟨"[u8; 2]", tag "Array" (.arr [u8.core, .nat 2])⟩

def expr (t : Term) (text : Text) (kind : J) : Term :=
  ⟨text, .obj [("kind", kind), ("ty", t.core)]⟩

def paren (x : Term) : Term := {x with text := "(" ++ x.text ++ ")"}
def result (t : Term) := expr t "result" (.str "Result")
def num (t : Term) (n : Int) := expr t (toString n) (tag "Int" (.str (toString n)))
def var (t : Term) (i : Nat) (name : String) := expr t name (tag "Local" (.nat i))
def bound (t : Term) (i : Nat) (name : String) := expr t name (tag "Bound" (.nat i))

def unary (t : Term) (op : String) (txt : Text) (x : Term) := expr t txt (tag op x.core)
def lift (x : Term) := unary math "Lift" x.text x
def castInt (x : Term) := unary math "Lift" (x.text ++ " as int") x
def old (t x : Term) := unary t "Old" ("old(" ++ x.text ++ ")") x
def neg (x : Term) := unary math "Neg" ("-" ++ x.text) x
def inv (x : Term) := unary boolean "Not" ("!" ++ x.text) x
def view (t x : Term) := unary (seqTy t) "View" x.text x
def len (x : Term) := unary math "SeqLen" (x.text ++ ".len()") x

def get (t x i : Term) :=
  expr t (x.text ++ "[" ++ i.text ++ "]") (tag "SeqIndex" (.arr [x.core, i.core]))

def binary (t : Term) (op symbol : String) (x y : Term) :=
  expr t (x.text ++ " " ++ symbol ++ " " ++ y.text) (tag "Binary" (.arr [.str op, x.core, y.core]))
def eq := binary boolean "Eq" "=="
def ne := binary boolean "Ne" "!="
def lt := binary boolean "Lt" "<"
def le := binary boolean "Le" "<="
def ge := binary boolean "Ge" ">="
def both := binary boolean "And" "&&"
def either := binary boolean "Or" "||"
def imp := binary boolean "Implies" "==>"
def iff := binary boolean "Iff" "<==>"
def add := binary math "Add" "+"
def sub := binary math "Sub" "-"
def mul := binary math "Mul" "*"
def div := binary math "Div" "/"
def mod := binary math "Mod" "%"

def machine (ty op : String) (text : Text) (args : List Term) :=
  expr (word ty) text (tag "Machine" (.arr [.str op, .str ty, .arr (args.map Term.core)]))
def plus (x y : Term) := machine "U8" "AddWrap" (x.text ++ " +% " ++ y.text) [x, y]
def minus (x y : Term) := machine "U8" "SubWrap" (x.text ++ " -% " ++ y.text) [x, y]
def xor32 (x y : Term) := machine "U32" "BitXor" (x.text ++ " ^ " ++ y.text) [x, y]

def call (t : Term) (i : Nat) (name : String) (args : List Term) :=
  expr t (name ++ "(" ++ Text.intercalate ", " (args.map Term.text) ++ ")")
    (tag "Call" (.arr [.nat i, .arr (args.map Term.core)]))

def iteTerm (t c x y : Term) :=
  expr t ("if " ++ c.text ++ " { " ++ x.text ++ " } else { " ++ y.text ++ " }")
    (tag "If" (.arr [c.core, x.core, y.core]))

def binder (i : Nat) (name : String) (t : Term) (range : J := .nil) : J :=
  .obj [("id", .nat i), ("name", .str name), ("range", range), ("ty", t.core)]

def range (i : Nat) (name : String) (lo hi : Term) : Term :=
  ⟨name ++ " in " ++ lo.text ++ ".." ++ hi.text, binder i name math (.arr [lo.core, hi.core])⟩

def all (binders : List Term) (body : Term) :=
  expr boolean ("forall |" ++ Text.intercalate ", " (binders.map Term.text) ++ "| " ++ body.text)
    (tag "Forall" (.arr [.arr (binders.map Term.core), body.core]))

def casesOf (t : Term) (name : String) (yes no : Term) :=
  expr boolean ("match result { Some(" ++ name ++ ") => " ++ yes.text ++ ", None => " ++ no.text ++ ", }")
    (tag "Match" (.arr [(result (option t)).core, .arr [
      .obj [("body", yes.core), ("pattern", tag "Some" (binder 0 name t))],
      .obj [("body", no.core), ("pattern", .str "None")]]]))

-- The two three-operand comparisons in the suite bind arguments once,
-- then lift fixed-width operands for the mathematical comparisons.
def chain (first second : Term) (strict : Bool) (x y z : Term) : Term :=
  let raised := fun (t : Term) i =>
    let b := bound t i "chain"
    if t.text == math.text then b else lift b
  let last := if strict then lt else le
  let prop := both (le (raised first 0) (raised second 1)) (last (raised second 1) (bound math 2 "chain"))
  let bind := fun i (t value body : Term) =>
    expr boolean "" (tag "Let" (.arr [binder i "chain" t, value.core, body.core]))
  ⟨x.text ++ " <= " ++ y.text ++ (if strict then " < " else " <= ") ++ z.text,
    (bind 0 first x (bind 1 second y (bind 2 math z prop))).core⟩

structure Param where
  name : String
  type : Term
  mode : String := "Value"

def val (s : String) (t : Term) : Param := {name := s, type := t}
def refMut (s : String) (t : Term) : Param := {name := s, type := t, mode := "RefMut"}
def shared (s : String) (t : Term) : Param := {name := s, type := t, mode := "Ref"}

structure Decl where
  idx : Nat
  name : String
  args : List Param
  ret : Term
  pre : List Term := []
  post : List Term := []
  decreases : List Term := []
  model : Option Term := none

structure Interface where
  moduleName : String
  decls : List Decl

def Interface.path (i : Interface) := "src/" ++ i.moduleName ++ ".spec.mkt"

private def parameter (p : Param) :=
  let mode := if p.mode == "RefMut" then "&mut " else if p.mode == "Ref" then "&" else ""
  p.name ++ ": " ++ mode ++ p.type.text

private def declaration (d : Decl) : Text :=
  let clause := fun (keyword : String) (xs : List Term) =>
    Text.join (xs.map fun x => " " ++ keyword ++ " " ++ x.text)
  (if d.model.isSome then "pub spec fn " else "pub fn ") ++ d.name ++
    "(" ++ Text.intercalate ", " (d.args.map parameter) ++ ")" ++
    (if d.ret.text.data.isEmpty then text "" else " -> " ++ d.ret.text) ++
    clause "requires" d.pre ++ clause "ensures" d.post ++ clause "decreases" d.decreases ++
    match d.model with
    | some body => " { " ++ body.text ++ " }"
    | none => text ";"

abbrev Files := List (String × List (List Nat))
abbrev Spelling := List (String × Text)

def spell (interfaces : List Interface) : Spelling :=
  interfaces.map fun i => (i.path, Text.intercalate " " (i.decls.map declaration))

-- Ignore whole-line comments, blank lines and standalone single-line
-- examples. The complete text, including those lines, is still a theorem
-- parameter and checked against the source digest from the release.
private def space (b : Nat) := b == 32 || b == 9 || b == 13

-- An example cannot open a block comment or a string around subsequent
-- declarations. These are exactly the character classes needed here.
private def exampleChar (b : Nat) :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) ||
    (text " !(),-:;=>[]_").data.contains b

def declarations (raw : List (List Nat)) : Text := Id.run do
  let mut lines := []
  for line in raw do
    if line.any (fun n => n == 10 || n > 255) then return ⟨[]⟩
    let s := (((line.dropWhile space).reverse).dropWhile space).reverse
    if s.isEmpty || [47,47].isPrefixOf s then continue
    if (text "example ").data.isPrefixOf s && s.getLast? == some 59 && s.count 59 == 1 &&
        s.all exampleChar then continue
    lines := s :: lines
  return ⟨List.intercalate [32] lines.reverse⟩

def read (files : Files) : Spelling := files.map fun (path, raw) => (path, declarations raw)

example : declarations [(text "example f() == true /*;").data, (text "pub fn f();").data,
    (text "example */ ;").data] ≠ text "pub fn f();" := by
  intro h
  have e := congrArg (fun t => t.data.head?) h
  change (some 101 : Option Nat) = some 112 at e
  contradiction

example : declarations [[47,47,10,97], [98]] = ⟨[]⟩ := by core_refl

private def paramLocal (p : Param) : J :=
  .obj [("ghost", .bool false), ("mutable", .bool false),
    ("origin", tag "Source" (.obj [("name", .str p.name), ("shadow", .nat 0)])), ("ty", p.type.core)]

private def clauses (xs : List Term) : J :=
  .arr (xs.map fun x => .obj [("origin", .str "SpecFile"), ("prop", x.core)])

private def expected (moduleName : String) (d : Decl) : J :=
  let head := [.nat d.idx, .obj [("module", .str moduleName), ("name", .str d.name)],
    .arr (d.args.map paramLocal), d.ret.core, clauses d.pre, .arr (d.decreases.map Term.core)]
  let args := d.args.zipIdx
  match d.model with
  | some body => .arr (head ++ [.arr (args.map fun (_, i) => .nat i), .bool (!d.decreases.isEmpty), body.core])
  | none => .arr (head ++ [.arr (args.map fun (p, i) =>
      .obj [("local", .nat i), ("mode", .str p.mode)]), clauses d.post])

def describe (interfaces : List Interface) : J :=
  let select := fun flag => interfaces.flatMap fun i =>
    (i.decls.filter fun d => d.model.isSome == flag).map (expected i.moduleName)
  .arr [.arr (select true), .arr (select false)]

-- Strip only source locations. Exact field order and types are retained,
-- including hidden integer lifts, binder IDs and call target numbers.
private def eraseSpans (paths : List String) (path : String) : Nat → J → Option J
  | 0, _ => none
  | k+1, .arr xs => return .arr (← xs.mapM (eraseSpans paths path k))
  | k+1, .obj xs => do
    for (key, span) in xs do
      if key == "span" then
        let i ← asNat (← field span "file")
        guard (paths[i]? == some path)
    let ys ← (xs.filter fun kv => kv.1 != "span").mapM fun (key,v) => do
      return (key, ← eraseSpans paths path k v)
    return .obj ys
  | _+1, j => some j

private def project (paths : List String) (model : Bool) (item : J × Nat) : Option J := do
  let (f,i) := item
  let name ← field f "name"
  let base := "src/" ++ (← asString (← field name "module"))
  let path := base ++ ".spec.mkt"
  guard (isTrue (← field f "public") && paths.contains path)
  let args ← asArray (← field f "params")
  let locals ← asArray (← field f "locals")
  let pre ← asArray (← field f "requires")
  -- Function parameter spans originate in the implementation. Model
  -- parameters and every contract expression originate in the spec.
  let origin := if model then path else base ++ ".mkt"
  let params ← eraseSpans paths origin 128 (.arr (locals.take args.length))
  let head := [.nat i, name, params, ← field f "ret", .arr pre, ← field f "decreases"]
  if model then
    guard (locals.length == args.length && isTrue (← field f "sealed"))
    eraseSpans paths path 128 (.arr (head ++ [.arr args, ← field f "recursive", ← field f "body"]))
  else
    let post ← asArray (← field f "ensures")
    guard (isFalse (← field f "test") &&
      isNull (← field f "intrinsic") && (← asArray (← field f "effects")).isEmpty)
    eraseSpans paths path 128 (.arr (head ++ [.arr args, .arr post]))

def projectCore (pathsExpected : List String) (j : J) : Option J := do
  let paths ← (← asArray (← field j "files")).mapM asString
  guard (paths.filter (·.endsWith ".spec.mkt") == pathsExpected)
  let specs ← asArray (← field j "spec_fns")
  let fns ← asArray (← field j "fns")
  let exported ← fns.zipIdx.filterM fun (f,_) => do
    let .bool pub ← field f "public" | none
    if isNull (← field f "intrinsic") then return pub
    guard (asString (← field (← field f "name") "module") == some "@builtin")
    return false
  return .arr [.arr (← specs.zipIdx.mapM (project paths true)), .arr (← exported.mapM (project paths false))]

end Windows.Sealed
