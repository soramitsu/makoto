import CounterPacket

/-! Generate both the printed proposition and its rule-2 syntax.
    Free variables have stable ordinals. Quantified array indices use
    the final number of surrounding binders, including later additions. -/
namespace Makoto.S1.Counter.Goals
open NativeProof CoreJson EvidenceSource
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

structure Term where
  text : String
  simple : Bool
  syntaxAt : Nat → J

def Term.arg (x : Term) := if x.simple then x.text else "(" ++ x.text ++ ")"
def variableAt (i : Nat) (name : String) : Term :=
  ⟨name,true,fun _ => .arr [.str "var",.nat i]⟩
def indexAt (i : Nat) : Term :=
  ⟨"w" ++ toString i,true,fun n => .arr [.str "var",.nat (n+i)]⟩
def num (i : Nat) : Term :=
  ⟨toString i ++ " : Int",false,fun _ => .arr [.str "int",.str (toString i)]⟩
def flag (b : Bool) : Term :=
  ⟨toString b,true,fun _ => .arr [.str "bool",.bool b]⟩
def bin (tag glyph : String) (x y : Term) : Term :=
  ⟨x.arg ++ " " ++ glyph ++ " " ++ y.arg,false,fun n => .arr [.str tag,x.syntaxAt n,y.syntaxAt n]⟩
def equal := bin "eq" "="
def lt := bin "lt" "<"
def le := bin "le" "≤"
def gt := bin "gt" ">"
def add := bin "add" "+"
def sub := bin "sub" "-"
def both := bin "and" "∧"
def either := bin "or" "∨"
def implies := bin "imp" "→"
def boolOf (x : Term) : Term :=
  ⟨"decide " ++ x.arg,false,fun n => .arr [.str "decide",x.syntaxAt n]⟩

def app (name : String) (args : List Term) : Term :=
  ⟨String.intercalate " " (name::args.map Term.arg),false,
    fun n => .arr [.str "app",.str name,.arr (args.map (·.syntaxAt n))]⟩

def size (x : Term) := app "Makoto.Seq.len" [x]
def get (x i : Term) := app "Makoto.Seq.get" [x,i]
def project (x : Term) (name : String) : Term :=
  ⟨x.arg ++ "." ++ name,x.simple,fun n => .arr [.str "proj",x.syntaxAt n,.str name]⟩

def update (x : Term) (name : String) (y : Term) : Term :=
  ⟨"{ " ++ x.arg ++ " with " ++ name ++ " := " ++ y.text ++ " }",false,
    fun n => .arr [.str "update",x.syntaxAt n,.str name,y.syntaxAt n]⟩

def forallIndex (i : Nat) (claim : Term) : Term :=
  let name := (indexAt i).text
  ⟨"∀ " ++ name ++ " : Int, " ++ claim.text,false,
    fun n => .arr [.str "forall",.str name,.str "Int",claim.syntaxAt n]⟩

def inside (x : Term) (n : Nat) := both (le (num 0) x) (le x (num n))

structure ShapeOf where
  carrier : J
  title : String
  valid : Nat → Term → Option Term

def intShape (n : Nat) : ShapeOf := ⟨.str "Int","Int",fun _ x => some (inside x n)⟩
def plainInt : ShapeOf := ⟨.str "Int","Int",fun _ _ => none⟩
def boolShape : ShapeOf := ⟨.str "Bool","Bool",fun _ _ => none⟩

def listShape (elem : ShapeOf) (width : Option Nat) : ShapeOf :=
  ⟨.arr [.str "list",elem.carrier],"List " ++ elem.title,fun i x => do
    let v := indexAt i
    let bound := (width.map num).getD (size x)
    let read ← elem.valid (i+1) (get x v)
    let cells := forallIndex i (implies (le (num 0) v) (implies (lt v bound) read))
    match width with
    | some n => return both (equal (size x) (num n)) cells
    | none => return both (le (num 0) (size x)) (both (le (size x) (num (2^64-1))) cells)⟩

def recordShape (d : Schema.StructDef) (fields : List (String × ShapeOf)) : ShapeOf :=
  ⟨.arr [.str "named",.str d.name.modName,.str d.name.name],"MakotoPkg." ++ Aggregate.title d,
    fun i x => do
      let terms ← fields.mapM fun (k,f) => f.valid i (project x k)
      let first::rest := terms | none
      return rest.foldl both first⟩

def shape (p : Schema.Program) : Nat → Schema.Ty → Option ShapeOf
  | 0,_ => none
  | _+1,.Int .U8 => some (intShape 255)
  | _+1,.Int .U16 => some (intShape 65535)
  | _+1,.Int .Usize => some (intShape (2^64-1))
  | _+1,.Bool => some boolShape
  | fuel+1,.Array t n => return listShape (← shape p fuel t) (some n)
  | fuel+1,.Slice t => return listShape (← shape p fuel t) none
  | fuel+1,.Struct i => do
    let .Struct d ← p.types[i]? | none
    let fields ← d.fields.mapM fun f => return ("f_" ++ f.name,← shape p fuel f.ty)
    return recordShape d fields
  | _,_ => none

structure Scope where
  vars : List (String × ShapeOf) := []
  hyps : List Term := []

def Scope.bind (s : Scope) (name : String) (ty : ShapeOf) :=
  ({s with vars := s.vars ++ [(name,ty)]},variableAt s.vars.length name)

def Scope.assume (s : Scope) (term : Term) : Scope := {s with hyps := s.hyps ++ [term]}
def Scope.well (s : Scope) (ty : ShapeOf) (x : Term) : Scope :=
  {s with hyps := s.hyps ++ (ty.valid 0 x).toList}

def Scope.render (s : Scope) (goal : Term) :=
  let args := s.vars.map fun (n,ty) => " (" ++ n ++ " : " ++ ty.title ++ ")"
  let premises := s.hyps.zipIdx.map fun (h,i) =>
    "  (h" ++ toString (i+1) ++ " : " ++ h.text ++ ") →\n"
  "∀" ++ String.join args ++ ",\n" ++ String.join premises ++ "  " ++ goal.text

structure Goal where
  fn : String
  site : Nat
  kind : String
  ordinal : Nat
  ctx : Scope
  claim : Term
  selector : Selector
  prepared : Bool

def Goal.name (g : Goal) :=
  g.fn ++ "#s" ++ toString g.site ++ "." ++ g.kind ++ "." ++ toString g.ordinal
def Goal.statement (g : Goal) := g.ctx.render g.claim
def Goal.binders (g : Goal) := g.ctx.vars.map Prod.fst
def Goal.carriers (g : Goal) := g.ctx.vars.map (fun x => x.2.carrier)
def Goal.hyps (g : Goal) := g.ctx.hyps.map (·.syntaxAt g.ctx.vars.length)
def Goal.raw (g : Goal) := g.claim.syntaxAt g.ctx.vars.length

theorem bound (s : Scope) (name : String) (ty : ShapeOf) (n : Nat) :
    ((s.bind name ty).1.vars.map Prod.fst)[s.vars.length]? = some name ∧
    (s.bind name ty).2.syntaxAt n = .arr [.str "var",.nat s.vars.length] := by
  simp [Scope.bind,variableAt]

#print axioms bound
end Makoto.S1.Counter.Goals
