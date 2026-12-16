import Lean.Data.Json.Basic

namespace NativeProof.StatementPrinter
open Lean

structure Output where
  text : String
  atomic : Bool := true
  nameLike : Bool := false
  deriving BEq

def operand (v : Output) := if v.atomic then v.text else "(" ++ v.text ++ ")"

structure State where
  scope : List (Nat × String) := []
  nextZ : Nat := 0
  witness : Nat := 1
  matchLet : Nat := 0

abbrev M := StateT State (Except String)

private def value (s : String) (atom := true) (name := false) : M Output := pure ⟨s,atom,name⟩

-- A1 §2. The observer supplies the original Core name, before escaping.
-- Trait members and concrete instances contain '<'. A nominal view
-- also needs escaping when its owner has no type arguments.
private def specName (s : String) : String :=
  if s.contains '<' || s.endsWith "::view" then
    let digit := fun n : Nat => Char.ofNat (if n < 10 then 48 + n else 87 + n)
    s.toUTF8.toList.foldl (fun out b =>
      (out.push (digit (b.toNat / 16))).push (digit (b.toNat % 16))) "0"
  else s

private def malformed {α : Type} (what : String) : M α := throw ("invalid Ukehi " ++ what)

private def arr (j : Json) : M (List Json) := do return (← liftM j.getArr?).toList

private def vars (j : Json) : M (Nat × Json) := do
  let [id,pref] ← arr j | malformed "binder"
  return (← liftM id.getNat?,pref)

/-- Each collision consumes the next declaration-wide index. Closed scopes
release their names without rewinding this counter. -/
def fresh (active : List (Nat × String)) (wanted : String) (next : Nat) :
    Nat → Option (String × Nat)
  | 0 => none
  | n+1 => if active.any (fun p => p.2 == wanted)
           then fresh active ("z" ++ toString next) (next+1) n
           else some (wanted,next)

def choose (j : Json) : M (Nat × String) := do
  let (id,pref) ← vars j
  let st ← get
  let (wanted,st) ← match ← arr pref with
    | [.str "Fixed",.str s] => pure (s,st)
    | [.str "Witness"] => pure ("c" ++ toString st.witness,{st with witness := st.witness+1})
    | [.str "MatchLet"] => pure ("m" ++ toString st.matchLet,{st with matchLet := st.matchLet+1})
    | _ => malformed "spelling"
  let some (name,next) := fresh st.scope wanted st.nextZ (st.scope.length+2) | malformed "fresh name"
  set {st with nextZ := next}
  return (id,name)

def withBinder (b : Nat × String) (visit : M α) : M α := do
  let previous := (← get).scope
  modify fun s => {s with scope := b :: previous}
  let x ← visit
  modify fun s => {s with scope := previous}
  return x

def carrier : Nat → Json → M Output
  | 0, _ => malformed "carrier depth"
  | d+1, j => do
    match ← arr j with
    | [.str "Unit"] => value "Unit" | [.str "Int"] => value "Int"
    | [.str "Bool"] => value "Bool" | [.str "Prop"] => value "Prop"
    | [.str "List",c] => value ("List " ++ operand (← carrier d c)) false
    | [.str "Map",k,v] => value (operand (← carrier d k) ++ " → Option " ++ operand (← carrier d v)) false
    | [.str "Set",e] => value (operand (← carrier d e) ++ " → Bool") false
    | [.str "Vector",c] => value ("Makoto.V2.Vec " ++ operand (← carrier d c)) false
    | [.str "Option",c] => value ("Option " ++ operand (← carrier d c)) false
    | [.str "Named",.str m,.str n] => value ("MakotoPkg.m_" ++ m ++ ".T_" ++ n)
    | _ => malformed "carrier"

def symbol : String → Option String
  | "Add" => some "+" | "Sub" => some "-" | "Mul" => some "*" | "Div" => some "/"
  | "Mod" => some "%" | "Eq" => some "=" | "Ne" => some "≠" | "Lt" => some "<"
  | "Le" => some "≤" | "Gt" => some ">" | "Ge" => some "≥" | "And" => some "∧"
  | "Or" => some "∨" | "Imp" => some "→" | "Iff" => some "↔" | _ => none

private def ctor (m t v : String) := "MakotoPkg.m_" ++ m ++ ".T_" ++ t ++ ".v_" ++ v

private def pattern (j : Json) : M (String × Option (Nat × String)) := do
  match ← arr j with
  | [.str "Some",.null] => return ("some _",none)
  | [.str "Some",b] => let b ← choose b; return ("some " ++ b.2,some b)
  | [.str "None"] => return ("none",none)
  | [.str "Ctor",.str m,.str t,.str v] => return (ctor m t v,none)
  | [.str "Wild"] => return ("_",none)
  | _ => malformed "pattern"

def resolve (scope : List (Nat × String)) (id : Nat) := scope.find? (fun b => b.1 == id)

private def term : Nat → Json → M Output
  | 0, _ => malformed "term depth"
  | d+1, j => do
    let visit := term d
    let ty := carrier (d+1)
    match ← arr j with
    | [.str "Var",id] =>
      let id ← liftM id.getNat?
      let some (_,n) := resolve (← get).scope id | malformed "unbound occurrence"
      value n true true
    | [.str "Const",.str n] => value n true true
    | [.str "Hole"] => value "_"
    | [.str "Ctor",.str m,.str t,.str v] => value (ctor m t v) true true
    | [.str "SpecFn",.str m,.str n] => value ("MakotoPkg.m_" ++ m ++ ".sf_" ++ specName n) true true
    | [.str "Int",.str n] | [.str "Nat",.str n] =>
      let [.str kind,_] ← arr j | malformed "numeric sort"
      let some z := n.toInt? | malformed "number"
      unless toString z == n do malformed "decimal spelling"
      value ("(" ++ n ++ " : " ++ kind ++ ")")
    | [.str "True"] => value "True" | [.str "False"] => value "False"
    | [.str "BTrue"] => value "true" | [.str "BFalse"] => value "false"
    | [.str "Unit"] => value "()"
    | [.str "Type",c] => ty c
    | [.str "App",h,args] =>
      let h ← visit h
      let args ← (← arr args).mapM visit
      value (String.intercalate " " (h.text :: args.map operand)) (args.isEmpty && h.atomic)
    | [.str "Infix",.str op,l,r] =>
      let some op := symbol op | malformed "operator"
      value (operand (← visit l) ++ " " ++ op ++ " " ++ operand (← visit r)) false
    | [.str "Not",e] => value ("¬" ++ operand (← visit e)) false
    | [.str "Neg",e] => value ("-" ++ operand (← visit e)) false
    | [.str "BNot",e] => value ("!" ++ operand (← visit e)) false
    | [.str "Forall",b,c,body] | [.str "Exists",b,c,body] =>
      let name ← choose b
      let sign := if (← arr j).head? == some (.str "Forall") then "∀ " else "∃ "
      let c ← ty c
      let v ← withBinder name (visit body)
      value (sign ++ name.2 ++ " : " ++ c.text ++ ", " ++ v.text) false
    | [.str "Let",b,c,v,body] =>
      let name ← choose b
      let c ← ty c
      let v ← visit v
      let body ← withBinder name (visit body)
      value ("let " ++ name.2 ++ " : " ++ c.text ++ " := " ++ v.text ++ "; " ++ body.text) false
    | [.str "Ite",c,l,r] =>
      value ("if " ++ (← visit c).text ++ " then " ++ operand (← visit l) ++ " else " ++ operand (← visit r)) false
    | [.str "Dite",w,c,l,r] =>
      let name ← choose w
      let c ← visit c
      let l ← withBinder name (visit l)
      let r ← withBinder name (visit r)
      value ("if " ++ name.2 ++ " : " ++ c.text ++ " then " ++ operand l ++ " else " ++ operand r) false
    | [.str "CIte",k,c,l,r] =>
      value ("@ite " ++ operand (← ty k) ++ " " ++ operand (← visit c) ++ " (Classical.propDecidable _) " ++
        operand (← visit l) ++ " " ++ operand (← visit r)) false
    | [.str "CDite",k,w,c,l,r] =>
      let name ← choose w
      let k ← ty k
      let c ← visit c
      let l ← withBinder name (visit l)
      let r ← withBinder name (visit r)
      value ("@dite " ++ operand k ++ " " ++ operand c ++ " (Classical.propDecidable _) (fun " ++ name.2 ++
        " => " ++ l.text ++ ") (fun " ++ name.2 ++ " => " ++ r.text ++ ")") false
    | [.str "Match",s,arms] =>
      let s ← visit s
      let arms ← (← arr arms).mapM fun a => do
        let [p,body] ← arr a | malformed "match arm"
        let (pat,binder) ← pattern p
        let v ← match binder with | some b => withBinder b (visit body) | none => visit body
        pure (" | " ++ pat ++ " => " ++ operand v)
      value ("match " ++ operand s ++ " with" ++ String.join arms) false
    | [.str "Proj",e,.str f] =>
      let e ← visit e
      value (operand e ++ "." ++ f) e.nameLike e.nameLike
    | [.str "StructLit",c,fs] =>
      let fs ← (← arr fs).mapM fun item => do
        let [.str f,v] ← arr item | malformed "structure field"
        return f ++ " := " ++ (← visit v).text
      let record := if fs.isEmpty then "{}" else "{ " ++ ", ".intercalate fs ++ " }"
      value ("(" ++ record ++ " : " ++ (← ty c).text ++ ")")
    | [.str "StructUpdate",e,.str f,v] =>
      value ("{ " ++ operand (← visit e) ++ " with " ++ f ++ " := " ++ (← visit v).text ++ " }") false
    | [.str "ListLit",c,xs] =>
      let xs ← (← arr xs).mapM visit
      value ("([" ++ ", ".intercalate (xs.map Output.text) ++ "] : List " ++ operand (← ty c) ++ ")")
    | [.str "NoneLit",c] => value ("(none : Option " ++ operand (← ty c) ++ ")")
    | _ => malformed "constructor or payload"

def frame (bindings : List (String × String)) (hyps : List String) (claim : String) : String :=
  let indent := if bindings.isEmpty then "" else "  "
  let pre := if bindings.isEmpty then "" else
    "∀" ++ String.join (bindings.map fun (n,c) => " (" ++ n ++ " : " ++ c ++ ")") ++ ",\n"
  let assumptions := hyps.zipIdx.map (fun (s,i) => indent ++ "(h" ++ toString (i+1) ++ " : " ++ s ++ ") →\n")
  pre ++ String.join assumptions ++ indent ++ claim

def printGoal (fuel : Nat) (bs hs : List Json) (claim : Json) : Except String (String × List String) :=
  (do
    let binders ← bs.mapM fun b => do
      let [v,t] ← arr b | malformed "declaration"
      let name ← choose v
      modify fun s => {s with scope := name :: s.scope}
      return (name.2,(← carrier fuel t).text)
    let premises ← hs.mapM (term fuel)
    let result ← term fuel claim
    return (frame binders (premises.map Output.text) result.text,binders.map Prod.fst) : M _).run' {}

theorem chosen_fresh (active : List (Nat × String)) (wanted : String) (next fuel : Nat)
    (name : String) (after : Nat) (ok : fresh active wanted next fuel = some (name,after)) :
    ∀ p ∈ active, p.2 ≠ name := by
  induction fuel generalizing wanted next with
  | zero => cases ok
  | succ n ih =>
    simp only [fresh] at ok
    split at ok
    next => exact ih _ _ ok
    next absent =>
      cases ok
      have free : ∀ id, (id,name) ∉ active := by simpa using absent
      intro ⟨id,text⟩ member eq
      exact free id (eq ▸ member)

end NativeProof.StatementPrinter
