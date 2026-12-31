import HostTypedGoalNames

/-! Print directly from regenerated obligations in published order.
    Infix grouping, application precedence and the statement-wide
    fallback counter follow the NativeProof statement printer. -/

namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText.Canonical
open Schema Raw.Full Raw.Full.Goal
open NativeProof EvidenceReplay EvidenceWire CoreVC.Native
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5500000

structure Part where
  text : String
  atomic : Bool := true
  named : Bool := false

def Part.term (v : Part) := if v.atomic then v.text else "(" ++ v.text ++ ")"

def symbol (s : String) : Part := ⟨s,true,true⟩
def literal (s : String) : Part := ⟨s,true,false⟩
def form (s : String) : Part := ⟨s,false,false⟩
def app (s : String) (xs : List Part) : Part :=
  ⟨" ".intercalate (s :: xs.map Part.term),xs.isEmpty,false⟩

def tyOf (p : Schema.Program) : Schema.Ty → Option Part
  | .Unit => some (symbol "Unit")
  | .Bool => some (symbol "Bool")
  | .Int _ | .MathInt => some (symbol "Int")
  | .Array t _ | .Slice t | .Seq t => do return app "List" [← tyOf p t]
  | .Option t => do return app "Option" [← tyOf p t]
  | .Struct i => do
    let some (.Struct d) := p.types[i]? | none
    return symbol ("MakotoPkg.m_" ++ d.name.modName ++ ".T_" ++ component d.name.name d.origin)
  | _ => none

def infixName : Raw.Full.Goal.Op → Option String
  | .add => some "+" | .sub => some "-" | .mul => some "*"
  | .eq => some "=" | .ne => some "≠" | .lt => some "<"
  | .le => some "≤" | .gt => some ">" | .ge => some "≥"
  | .and => some "∧" | .or => some "∨" | .imp => some "→"
  | .iff => some "↔" | .div => some "/" | .mod => some "%"
  | _ => none

def resolve (scope : Scope) (x : Raw.Full.Goal.Name) : Option String :=
  (scope.find? fun kv => decide (kv.1 = x)).map Prod.snd

def renderTerm (p : Schema.Program) (source : List Origin) : Nat → Scope → Term → Print Part
  | 0,_,_ => failure
  | n+1,scope,t => do
    let sub := renderTerm p source n scope
    match t with
    | .var x => return symbol (← resolve scope x)
    | .int v => return literal s!"({v} : Int)"
    | .prop b => return literal (if b then "True" else "False")
    | .node .Bool (.bool b) .nil => return literal (if b then "true" else "false")
    | .node .Unit .unit .nil => return literal "()"
    | .node (.Array ty _) .list a | .node (.Slice ty) .list a | .node (.Seq ty) .list a =>
      let terms := (← (← parts a).mapM sub).map Part.text
      return literal ("([" ++ ", ".intercalate terms ++ "] : List " ++ (← tyOf p ty).term ++ ")")
    | .node (.Option ty) .none .nil =>
      return literal ("(none : Option " ++ (← tyOf p ty).term ++ ")")
    | .node (.Option _) .some (.cons a .nil) => return app "some" [← sub a]
    | .node (.Struct i) .record a =>
      let fields ← (← parts a).zipIdx.mapM fun (v,j) => do
        return (← member p i j) ++ " := " ++ (← sub v).text
      let some (.Struct s) := p.types[i]? | failure
      guard (s.fields.length = fields.length)
      let record := if fields.isEmpty then "{}" else "{ " ++ ", ".intercalate fields ++ " }"
      return literal ("(" ++ record ++ " : " ++ (← tyOf p (.Struct i)).text ++ ")")
    | .bin .tdiv a b => return app "Int.tdiv" [← sub a,← sub b]
    | .bin .tmod a b => return app "Int.tmod" [← sub a,← sub b]
    | .bin op a b => return form ((← sub a).term ++ " " ++ (← infixName op) ++ " " ++ (← sub b).term)
    | .word op w s a b =>
      return app (← bits op) [literal s!"({w} : Nat)",literal (if s then "true" else "false"),← sub a,← sub b]
    | .neg a => return form ("-" ++ (← sub a).term)
    | .not a => return form ("¬" ++ (← sub a).term)
    | .test false a => return app "decide" [← sub a]
    | .ite c a b =>
      guard (branch c)
      return form ("if " ++ (← sub c).text ++ " then " ++ (← sub a).term ++ " else " ++ (← sub b).term)
    | .all x ty a =>
      let wanted ← if x % 2 = 0 then some s!"w{x/2}" else
        match a with
        | .bin .imp _ body => recover source x false body
        | _ => none
      let name ← fresh scope wanted
      let inner ← renderTerm p source n ((.bound x,name)::scope) a
      return form ("∀ " ++ name ++ " : " ++ (← tyOf p ty).text ++ ", " ++ inner.text)
    | .len a => return app "Makoto.Seq.len" [← sub a]
    | .get _ a i => return app "Makoto.Seq.get" [← sub a,← sub i]
    | .set false a i v => return app "Makoto.Seq.update" [← sub a,← sub i,← sub v]
    | .fill k a => return app "List.replicate" [literal s!"({k} : Nat)",← sub a]
    | .field i j a =>
      let v ← sub a
      return ⟨v.term ++ "." ++ (← member p i j),v.named,v.named⟩
    | .update i j a v =>
      return form ("{ " ++ (← sub a).term ++ " with " ++ (← member p i j) ++ " := " ++ (← sub v).text ++ " }")
    | .isSome a => return app "Option.isSome" [← sub a]
    | .app i a =>
      let fn ← match p.specFns[i]? with
        | some f => some ("MakotoPkg.m_" ++ f.name.modName ++ ".sf_" ++ f.name.name)
        | none => HostQuestions.Fixed.symbol p i
      return app fn (← (← parts a).mapM sub)
    | .part a i j => return app "Makoto.Seq.subrange" [← sub a,← sub i,← sub j]
    | .loan a i j => return app "Makoto.V2.list_slice" [← sub a,← sub i,← sub j]
    | .splice a i j v => return app "Makoto.V2.list_splice" [← sub a,← sub i,← sub j,← sub v]
    | .pick (.Option ty) (some 1) (some x) s a (.pick (.Option u) (some 0) none r b (.prop false)) =>
      guard (ty = u ∧ r = s)
      let scrutinee ← sub s
      let name ← fresh scope (← recover source x true a)
      let arm ← renderTerm p source n ((.bound x,name)::scope) a
      return form ("match " ++ scrutinee.term ++ " with | some " ++ name ++
        " => " ++ arm.term ++ " | none => " ++ (← sub b).term)
    | _ => failure

def frame (bindings : List (String × String)) (hyps : List String) (claim : String) : String :=
  let indent := if bindings.isEmpty then "" else "  "
  let pre := if bindings.isEmpty then "" else
    "∀" ++ String.join (bindings.map fun (n,c) => " (" ++ n ++ " : " ++ c ++ ")") ++ ",\n"
  let assumptions := hyps.zipIdx.map (fun (s,i) => indent ++ "(h" ++ toString (i+1) ++ " : " ++ s ++ ") →\n")
  pre ++ String.join assumptions ++ indent ++ claim

def enter (f : Func) : List Var → Scope → Print Scope
  | [],scope => pure scope.reverse
  | x::xs,scope => do
    let name ← fresh scope (← role f x.role)
    enter f xs ((x.name,name)::scope)

def printLine (p : Schema.Program) (source : List Origin) (line : Ukehi.Line) : Print String := do
  match line.2 with
  | .example term => return (← renderTerm p source 512 [] term).text
  | .obligation g =>
    let f ← owner p line.1.kind line.1.item
    let scope ← enter f g.binders []
    let types ← g.binders.mapM (fun v => tyOf p v.ty)
    let sub := renderTerm p source 512 scope
    let hs ← g.hyps.mapM sub
    let claim ← sub g.claim
    return frame ((scope.map Prod.snd).zip (types.map Part.text)) (hs.map Part.text) claim.text

def statement (p : Schema.Program) (line : Ukehi.Line) : Option String :=
  (printLine p (origins p) line).run' 0

/-- The public identifier, class and ordinal are checked separately.
    Only the source owner and formula affect the statement bytes. -/
theorem ownerOnly (p : Schema.Program) {k l : Ukehi.Label} (g : Ukehi.Claim)
    (kind : k.kind = l.kind) (item : k.item = l.item) :
    statement p (k,g) = statement p (l,g) := by
  cases k; cases l
  cases kind; cases item
  cases g <;> rfl

theorem groundOnly (p : Schema.Program) (k : Ukehi.Label) (t : Term) :
    statement p (k,.example t) =
      ((renderTerm p (origins p) 512 [] t).run' 0).map Part.text := by
  let start := (renderTerm p (origins p) 512 [] t).run 0
  change Option.map Prod.fst (start.bind fun v => some (v.1.text,v.2)) =
    (start.map Prod.fst).map Part.text
  cases start <;> rfl

#print axioms ownerOnly
#print axioms groundOnly
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText.Canonical
