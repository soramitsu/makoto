import Schema

/-! Regenerate the supported nominal type declarations and the fixed
    lengths in their positive well-formedness premises. Every access
    path is built from the actual declaration in the Core type table. -/
namespace Makoto.S1.Aggregate
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def identifier (name : String) :=
  match name.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun a => a.isAlphanum || a == '_')

def int (n : Nat) := "(" ++ toString n ++ " : Int)"
def paren (s : String) := "(" ++ s ++ ")"
def both (a b : String) := paren a ++ " ∧ " ++ paren b
def range (name : String) (n : Nat) :=
  both (int 0 ++ " ≤ " ++ name) (name ++ " ≤ " ++ int n)

def lengthOf (x : String) := "(Makoto.Seq.len " ++ x ++ ")"

def arrayFact (x : String) (n : Nat) :=
  let cell := "(Makoto.Seq.get " ++ x ++ " w0)"
  both (lengthOf x ++ " = " ++ int n)
    ("∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < " ++ int n ++ ") → " ++ paren (range cell 255) ++ ")")

def title (d : Schema.StructDef) :=
  "m_" ++ d.name.modName ++ ".T_" ++ d.name.name

structure Shape where
  ty : String
  initial : String
  fact : String → String
  arrays : List (List String × Nat)

def byte : Shape := ⟨"Int",int 0,(range · 255),[]⟩
def array (n : Nat) : Shape := ⟨"List Int","([] : List Int)",(arrayFact · n),[([],n)]⟩

def fieldFacts (fields : List (String × Shape)) (x : String) :=
  let parts := fields.map fun (name,v) => v.fact (x ++ "." ++ name)
  match parts with
  | [] => "True"
  | f :: fs => fs.foldl both f

def record (d : Schema.StructDef) (fields : List (String × Shape)) : Shape :=
  let name := "MakotoPkg." ++ title d
  let values := fields.map (fun (n,v) => n ++ " := " ++ v.initial)
  let sites := fields.flatMap fun (n,v) => v.arrays.map fun (path,k) => (n :: path,k)
  ⟨name,"({ " ++ String.intercalate ", " values ++ " } : " ++ name ++ ")",
    fieldFacts fields,sites⟩

def shape (prev : List Shape) : Schema.Ty → Option Shape
  | .Int .U8 => some byte
  | .Array (.Int .U8) n => some (array n)
  | .Struct k => prev[k]?
  | _ => none

def declarations (all : List Schema.TypeDef) :
    Option (List Shape × String) := do
  let (items,body) ← all.foldlM (fun (acc : List Shape × String) decl => do
    let .Struct d := decl | none
    guard (identifier d.name.name && identifier d.name.modName &&
      !d.fields.isEmpty && !d.linear && !d.copy && d.origin.isNone &&
      decide (d.fields.map Schema.FieldDef.name).Nodup)
    let fs ← d.fields.mapM fun f => do
      guard (identifier f.name)
      return ("f_" ++ f.name,← shape acc.1 f.ty)
    let result := record d fs
    let members := fs.map (fun (n,v) => "  " ++ n ++ " : " ++ v.ty ++ "\n")
    let text := "structure " ++ title d ++ " where\n" ++ String.join members ++
      "deriving DecidableEq\ninstance : Inhabited " ++ result.ty ++ " :=\n  ⟨" ++
      result.initial ++ "⟩\n\n"
    pure (acc.1 ++ [result],acc.2 ++ text)) ([],"")
  guard (decide (items.map Shape.ty).Nodup)
  return (items, "import Makoto.Prelude\nimport Makoto.Proof.Termination\n\n" ++
    "namespace MakotoPkg\nnoncomputable section\n\n" ++ body ++ "end\nend MakotoPkg\n")

def access (x : String) (fields : List String) :=
  fields.foldl (fun p n => p ++ "." ++ n) x

def update (x index value : String) : List String → String
  | [] => "Makoto.Seq.update " ++ x ++ " " ++ index ++ " " ++ value
  | n :: more => "{ " ++ x ++ " with " ++ n ++ " := " ++
      update (x ++ "." ++ n) index value more ++ " }"

structure Scope where
  vars : List (String × String)
  hyps : List String
  facts : List (Nat × List String × Nat)
  aliases : List (Nat × Nat)

def Scope.bind (σ : Scope) (name : String) (slot : Shape) : Scope :=
  { σ with
    vars := σ.vars ++ [(name,slot.ty)],
    hyps := σ.hyps ++ [slot.fact name],
    facts := σ.facts ++ slot.arrays.map (fun p => (σ.vars.length,p)) }

def Scope.render (σ : Scope) (goal : String) :=
  let args := σ.vars.map fun (n,ty) => " (" ++ n ++ " : " ++ ty ++ ")"
  let premises := σ.hyps.zipIdx.map fun (hyp,i) =>
    "  (h" ++ toString (i+1) ++ " : " ++ hyp ++ ") →\n"
  "∀" ++ String.join args ++ ",\n" ++ String.join premises ++ "  " ++ goal

def Scope.call (σ : Scope) (site : Nat) (name : String) (slot : Shape) : Scope :=
  let temp := "cw" ++ toString site ++ "_0"
  let step := σ.bind temp slot
  {step with
    vars := step.vars ++ [(name,slot.ty)],
    hyps := step.hyps ++ [name ++ " = " ++ temp],
    aliases := step.aliases ++ [(step.vars.length,σ.vars.length)]}

def Scope.store (σ : Scope) (x path index next : String) (names : List String)
    (k v : Nat) (slot : Shape) : Scope :=
  let after := {σ with
    vars := σ.vars ++ [(index,"Int")],
    hyps := σ.hyps ++ [index ++ " = " ++ int k,range index (2^64-1),
      index ++ " < " ++ lengthOf path,
      next ++ " = " ++ paren (update x index (int v) names)]}
  after.bind next slot

theorem Scope.bound (σ : Scope) (name : String) (slot : Shape)
    {path : List String} {width : Nat} (source : (path,width) ∈ slot.arrays) :
    let result := σ.bind name slot
    (result.vars.map Prod.fst)[σ.vars.length]? = some name ∧
      slot.fact name ∈ result.hyps ∧ (σ.vars.length,path,width) ∈ result.facts := by
  simp [Scope.bind,source]

theorem Scope.returned (σ : Scope) (site : Nat) (name : String) (slot : Shape) :
    let result := σ.call site name slot
    (σ.vars.length+1,σ.vars.length) ∈ result.aliases ∧
      (name ++ " = " ++ ("cw" ++ toString site ++ "_0")) ∈ result.hyps := by
  simp [Scope.call,Scope.bind]

#print axioms Scope.bound
#print axioms Scope.returned
end Makoto.S1.Aggregate
