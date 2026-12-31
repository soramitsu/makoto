import SchemaSyntax
import audit.NativeProof.EvidenceWire

/-! Declaration text for the Windows Core fragment. This renders data for
    byte comparisons only. It never elaborates text from a release packet. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Ofuda.Definitions
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def piece (s : String) : String :=
  if !s.isEmpty && !s.front.isDigit && s.toList.all (fun c => c.isAlphanum || c == '_')
  then s else "0" ++ String.join (s.toUTF8.data.toList.map fun b => NativeProof.EvidenceWire.byteHex b.toNat)

def named (q : QName) (k : String) := "m_" ++ piece q.modName ++ "." ++ k ++ "_" ++ piece q.name

def variableName (d : LocalDecl) : Option String := do
  let .Source name n := d.origin | none
  return "x" ++ toString n ++ "_" ++ piece name

def binderName (b : Binder) := "b" ++ toString b.id ++ "_" ++ piece b.name

def spelling : Ty → Option String
  | .Int _ | .MathInt => some "Int"
  | .Seq (.Int _) | .Seq .MathInt => some "List Int"
  | .Bool => some "Prop"
  | _ => none

def opText : SpecBinOp → String
  | .Add => "+" | .Sub => "-" | .Mul => "*" | .Div => "/" | .Mod => "%"
  | .Eq => "=" | .Ne => "≠" | .Lt => "<" | .Le => "≤" | .Gt => ">" | .Ge => "≥"
  | .And => "∧" | .Or => "∨" | .Implies => "→" | .Iff => "↔"

def par (atom : Bool) (s : String) := if atom then "(" ++ s ++ ")" else s

def call (head : String) (args : List String) := String.intercalate " " (head :: args)

def bounds (x lo hi : String) := "((" ++ lo ++ " ≤ " ++ x ++ ") ∧ (" ++ x ++ " < " ++ hi ++ "))"

def wordText : MachineOp → IntTy → List String → Option String
  | .BitXor,.U32,[a,b] => some (call "Makoto.bxor (32 : Nat) false" [a,b])
  | .AddWrap,.U8,[a,b] => some ("(" ++ a ++ " + " ++ b ++ ") % (256 : Int)")
  | .Cast,.U8,[a] => some a
  | _,_,_ => none

/-- Lexical name environment, keyed by the original binder indices. -/
abbrev Scope := List (Nat × String)

def expr (p : Program) (f : SpecFn) : Nat → Scope → Nat → Bool → Spec → Option String
  | 0,_,_,_,_ => none
  | n+1,bs,i,atom,t => do
    let child := expr p f n bs i true
    let emit := par atom
    match t.kind with
    | .Local l => variableName (← f.locals[l]?)
    | .Bound b => bs.lookup b
    | .Lift v => expr p f n bs i atom v
    | .Int s =>
      let some k := s.toInt? | none
      guard (s = toString k)
      return "(" ++ s ++ " : Int)"
    | .IntMin .I32 => return "(-2147483648 : Int)"
    | .Neg v => return emit ("-" ++ (← child v))
    | .Not v => return emit ("¬" ++ (← child v))
    | .Binary op a b => return emit ((← child a) ++ " " ++ opText op ++ " " ++ (← child b))
    | .Machine op w args =>
      let text ← wordText op w (← args.mapM child)
      return if op == .Cast then text else emit text
    | .SeqLen a => return emit (call "Makoto.Seq.len" [← child a])
    | .SeqIndex a b => return emit (call "Makoto.Seq.get" [← child a,← child b])
    | .SeqUpdate a b c => return emit (call "Makoto.Seq.update" [← child a,← child b,← child c])
    | .SeqSubrange a b c => return emit (call "Makoto.Seq.subrange" [← child a,← child b,← child c])
    | .SeqEmpty =>
      let .Seq .MathInt := t.ty | none
      return "([] : List Int)"
    | .SeqPush a b => return emit (call "Makoto.Seq.push" [← child a,← child b])
    | .Call j vs =>
      let g ← p.specFns[j]?
      guard (g.params.length = vs.length)
      return emit (call ("MakotoPkg." ++ named g.name "sf") (← vs.mapM child))
    | .If c a b =>
      let label := if f.recursive then "c" ++ toString i ++ " : " else ""
      return emit ("if " ++ label ++ (← expr p f n bs i false c) ++ " then " ++
        (← expr p f n bs (i+1) true a) ++ " else " ++ (← expr p f n bs (i+1) true b))
    | .Let b a body =>
      guard b.range.isNone
      if b.name == "chain" && i == 0 then
        let arg ← child a
        return ← expr p f n ((b.id,arg)::bs) i atom body
      let name := binderName b
      return emit ("let " ++ name ++ " : " ++ (← spelling b.ty) ++ " := " ++
        (← expr p f n bs i false a) ++ "; " ++ (← expr p f n ((b.id,name)::bs) i false body))
    | .Forall vs v =>
      guard (!vs.isEmpty)
      let mut ctx := bs
      let mut layers := []
      for b in vs do
        let .MathInt := b.ty | none
        let some (lo,hi) := b.range | none
        let x := binderName b
        let bound := expr p f n ctx i true
        layers := ("∀ " ++ x ++ " : Int, " ++ bounds x (← bound lo) (← bound hi) ++ " → ") :: layers
        ctx := (b.id,x)::ctx
      let body ← expr p f n ctx i true v
      let some result := layers.foldl (fun prev layer =>
        some (layer ++ ((prev.map (par true)).getD body))) (none : Option String) | none
      return emit result
    | _ => none

/-- A printed call has an in-table name, matching arity and the full
    ordered set of translated arguments. -/
theorem called {p : Program} {f : SpecFn} {n i j : Nat} {bs : Scope}
    {atom : Bool} {vs : List Spec} {ty : Ty} {span : Span} {s : String}
    (ok : expr p f (n+1) bs i atom ⟨.Call j vs,ty,span⟩ = some s) :
    ∃ g args, p.specFns[j]? = some g ∧ g.params.length = vs.length ∧
      vs.mapM (expr p f n bs i true) = some args ∧
      s = par atom (call ("MakotoPkg." ++ named g.name "sf") args) := by
  simp only [expr,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨g,lookup,_,test,args,built,rfl⟩ := ok
  by_cases h : g.params.length = vs.length
  · exact ⟨g,args,lookup,h,built,rfl⟩
  · simp [guard,h] at test

/-- Successful traversal preserves every position including end-of-list.
    In particular an unsupported argument or declaration cannot disappear. -/
theorem positions {α β : Type} {xs : List α} {ys : List β} {op : α → Option β}
    (ok : xs.mapM op = some ys) :
    xs.length = ys.length ∧ ∀ j : Nat, xs[j]?.bind op = ys[j]? := by
  induction xs generalizing ys with
  | nil => simp at ok; subst ys; simp
  | cons a tail ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨b,one,rest,later,rfl⟩ := ok
    obtain ⟨size,index⟩ := ih later
    refine ⟨by simp [size],?_⟩
    intro j
    cases j with
    | zero => exact one
    | succ j => exact index j

#print axioms called
#print axioms positions

end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Ofuda.Definitions
