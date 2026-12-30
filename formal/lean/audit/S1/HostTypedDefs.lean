import HostTypedDefsTerms

/-! Reconstruct the complete definitions block for the supported declaration
    shapes, in Core order. Constants are inlined at use sites. Refinements
    share their base representation. Neither emits a separate declaration. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Ofuda.Definitions
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def recordDecl (s : StructDef) : Option String := do
  let name := named s.name "T"
  let mut fields := ""
  let mut values := []
  for field in s.fields do
    let .Int _ := field.ty | none
    let x := "f_" ++ piece field.name
    fields := fields ++ "  " ++ x ++ " : Int\n"
    values := values ++ [x ++ " := (0 : Int)"]
  let d := if values.isEmpty then "{}" else "{ " ++ String.intercalate ", " values ++ " }"
  return "structure " ++ name ++ " where\n" ++ fields ++ "deriving DecidableEq\n" ++
    "instance : Inhabited MakotoPkg." ++ name ++ " :=\n  ⟨(" ++ d ++ " : MakotoPkg." ++ name ++ ")⟩\n\n"

/-- Two unary constructors carrying a task of unit and an empty record. -/
def resultDecl (p : Program) (e : EnumDef) : Option String := do
  let [a,b] := e.variants | none
  let [[.Task .Unit],[.Struct i]] := e.payloads | none
  let .Struct err ← p.types[i]? | none
  guard err.fields.isEmpty
  let name := named e.name "T"
  let typeName := "MakotoPkg." ++ name
  let errName := "MakotoPkg." ++ named err.name "T"
  let x := "v_" ++ piece a
  let y := "v_" ++ piece b
  let field := named e.name "field"
  return "inductive " ++ name ++ " where\n  | " ++ x ++ " (p0 : Unit)\n  | " ++ y ++
    " (p0 : " ++ errName ++ ")\nderiving DecidableEq\ninstance : Inhabited " ++ typeName ++
    " :=\n  ⟨" ++ typeName ++ "." ++ x ++ " ()⟩\ndef " ++ named e.name "tag" ++ " : " ++
    typeName ++ " → Int\n  | ." ++ x ++ " _ => (0 : Int)\n  | ." ++ y ++ " _ => (1 : Int)\ndef " ++
    field ++ "_0_0 : " ++ typeName ++ " → Unit\n  | ." ++ x ++ " p0 => p0\n  | _ => ()\ndef " ++
    field ++ "_1_0 : " ++ typeName ++ " → " ++ errName ++ "\n  | ." ++ y ++
    " p0 => p0\n  | _ => ({} : " ++ errName ++ ")\n\n"

def typeDecl (p : Program) : TypeDef → Option String
  | .Struct s => recordDecl s
  | .Enum e => resultDecl p e
  | .Refine r => do
    let .Struct i := r.base | none
    let .Struct _ ← p.types[i]? | none
    return ""

def parameter (x : LocalDecl) : Option String := do
  return " (" ++ (← variableName x) ++ " : " ++ (← spelling x.ty) ++ ")"

def sequenceDomain (x : LocalDecl) : Option String := do
  let v ← variableName x
  let .Seq (.Int w) := x.ty | none
  let top ← match w with
    | .U8 => some "255"
    | .U64 => some "18446744073709551615"
    | _ => none
  let a := "(Makoto.Seq.get " ++ v ++ " w0)"
  return "∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len " ++ v ++
    ")) → (((0 : Int) ≤ " ++ a ++ ") ∧ (" ++ a ++ " ≤ (" ++ top ++ " : Int))))"

def recursion (p : Program) (f : SpecFn) (params : List LocalDecl) : Option String := do
  let a :: args := params | none
  match args with
  | [] | [⟨_,.MathInt,_,_,_⟩] => pure ()
  | _ => none
  match f.ret with
  | .Int .U8 | .MathInt => pure ()
  | _ => none
  let [measure] := f.decreases | none
  let seq ← sequenceDomain a
  let domain ← match f.requires with
    | [] => some seq
    | [c] => do pure ("(" ++ seq ++ ") ∧ " ++ (← expr p f 128 [] 0 true c.prop))
    | _ => none
  let body ← expr p f 128 [] 1 false f.body
  let dec ← expr p f 128 [] 0 true measure
  return "@dite Int (" ++ domain ++ ") (Classical.propDecidable _) (fun g0 => " ++
    body ++ ") (fun g0 => (0 : Int))\ntermination_by (" ++ dec ++
    " + (1 : Int)).toNat\ndecreasing_by makoto_decreasing"

def specDecl (p : Program) (f : SpecFn) : Option String := do
  guard (f.params = List.range f.locals.length)
  let args ← f.locals.mapM parameter
  let ret ← spelling f.ret
  let body ← if f.recursive then recursion p f f.locals else do
    guard f.decreases.isEmpty
    expr p f 128 [] 0 false f.body
  return "def " ++ named f.name "sf" ++ String.join args ++ " : " ++ ret ++ " :=\n  " ++ body ++ "\n\n"

def block (types specs : List String) : List UInt8 :=
  ("import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\n" ++
    String.join types ++ String.join specs ++ "end\nend MakotoPkg\n").toUTF8.data.toList

def render (p : Program) : Option (List UInt8) := do
  let types ← p.types.mapM (typeDecl p)
  let specs ← p.specFns.mapM (specDecl p)
  return block types specs

/-- Every emitted specification identifies the definition, the entire
    parameter vector in local order, the result and the selected body. -/
theorem printed {p : Program} {f : SpecFn} {s : String} (ok : specDecl p f = some s) :
    f.params = List.range f.locals.length ∧
    ∃ args ret body, f.locals.mapM parameter = some args ∧ spelling f.ret = some ret ∧
      (if f.recursive then recursion p f f.locals else expr p f 128 [] 0 false f.body) = some body ∧
      s = "def " ++ named f.name "sf" ++ String.join args ++ " : " ++ ret ++ " :=\n  " ++ body ++ "\n\n" := by
  by_cases aligned : f.params = List.range f.locals.length
  · refine ⟨aligned,?_⟩
    cases branch : f.recursive <;>
      simp only [specDecl,guard,aligned,if_true,branch,Bool.false_eq_true,if_false,
        Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok ⊢
    · obtain ⟨_,_,args,params,ret,ty,_,_,body,step,rfl⟩ := ok
      exact ⟨args,ret,body,params,ty,step,rfl⟩
    · obtain ⟨_,_,args,params,ret,ty,body,step,rfl⟩ := ok
      exact ⟨args,ret,body,params,ty,step,rfl⟩
  · simp only [specDecl,guard,if_neg aligned] at ok
    contradiction

def Complete (p : Program) (bs : List UInt8) : Prop :=
  ∃ types specs, bs = block types specs ∧ p.types.length = types.length ∧
    p.specFns.length = specs.length ∧
    (∀ i : Nat, p.types[i]?.bind (typeDecl p) = types[i]?) ∧
    (∀ i : Nat, p.specFns[i]?.bind (specDecl p) = specs[i]?)

/-- No accepted block can skip, reorder or substitute an emitted fragment. -/
theorem complete {p : Program} {bs : List UInt8} (ok : render p = some bs) :
    Complete p bs := by
  simp only [render,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨types,a,specs,b,rfl⟩ := ok
  exact ⟨types,specs,rfl,(positions a).1,(positions b).1,(positions a).2,(positions b).2⟩

theorem Complete.declaration {p : Program} {bs : List UInt8}
    (ok : Complete p bs) {i : Nat} {f : SpecFn} (atFn : p.specFns[i]? = some f) :
    ∃ s, specDecl p f = some s := by
  obtain ⟨_,specs,_,_,len,_,items⟩ := ok
  have hi : i < specs.length := by
    rw [← len]
    exact (List.getElem?_eq_some_iff.mp atFn).choose
  exact ⟨specs[i],by simpa [atFn,hi] using items i⟩

#print axioms printed
#print axioms complete
#print axioms Complete.declaration

end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Ofuda.Definitions
