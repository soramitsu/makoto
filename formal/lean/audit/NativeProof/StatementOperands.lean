import Lean
import audit.NativeProof.StatementOperandRules
import audit.NativeProof.StatementCarriers

namespace NativeProof.StatementOperands
open Lean StatementOperandSource StatementOperandRules StatementPrinter

/-- For these constructors the two flags are independent of the subterms' text.
Raw payloads are retained so that success refers to the actual printer. -/
inductive Fixed where
  | fVar (id : Nat)
  | fConst (name : String)
  | fHole
  | fCtor (module : String) (ty : String) (variant : String)
  | fSpecFn (module : String) (name : String)
  | fInt (spelling : String)
  | fNat (spelling : String)
  | fTrue
  | fFalse
  | fBTrue
  | fBFalse
  | fUnit
  | fInfix (op : String) (l : Json) (r : Json)
  | fNot (e : Json)
  | fNeg (e : Json)
  | fBNot (e : Json)
  | fForall (b : Json) (ty : Json) (body : Json)
  | fExists (b : Json) (ty : Json) (body : Json)
  | fLet (b : Json) (ty : Json) (v : Json) (body : Json)
  | fIte (c : Json) (a : Json) (b : Json)
  | fDite (w : Json) (c : Json) (a : Json) (b : Json)
  | fCIte (ty : Json) (c : Json) (a : Json) (b : Json)
  | fCDite (ty : Json) (w : Json) (c : Json) (a : Json) (b : Json)
  | fMatch (s : Json) (arms : Json)
  | fStructLit (ty : Json) (fields : Json)
  | fStructUpdate (e : Json) (f : String) (v : Json)
  | fListLit (ty : Json) (values : Json)
  | fNoneLit (ty : Json)

def Fixed.raw : Fixed → Json
  | .fVar id => .arr #[.str "Var", toJson id]
  | .fConst name => .arr #[.str "Const", .str name]
  | .fHole => .arr #[.str "Hole"]
  | .fCtor module ty variant => .arr #[.str "Ctor", .str module, .str ty, .str variant]
  | .fSpecFn module name => .arr #[.str "SpecFn", .str module, .str name]
  | .fInt spelling => .arr #[.str "Int", .str spelling]
  | .fNat spelling => .arr #[.str "Nat", .str spelling]
  | .fTrue => .arr #[.str "True"]
  | .fFalse => .arr #[.str "False"]
  | .fBTrue => .arr #[.str "BTrue"]
  | .fBFalse => .arr #[.str "BFalse"]
  | .fUnit => .arr #[.str "Unit"]
  | .fInfix op l r => .arr #[.str "Infix", .str op, l, r]
  | .fNot e => .arr #[.str "Not", e]
  | .fNeg e => .arr #[.str "Neg", e]
  | .fBNot e => .arr #[.str "BNot", e]
  | .fForall b ty body => .arr #[.str "Forall", b, ty, body]
  | .fExists b ty body => .arr #[.str "Exists", b, ty, body]
  | .fLet b ty v body => .arr #[.str "Let", b, ty, v, body]
  | .fIte c a b => .arr #[.str "Ite", c, a, b]
  | .fDite w c a b => .arr #[.str "Dite", w, c, a, b]
  | .fCIte ty c a b => .arr #[.str "CIte", ty, c, a, b]
  | .fCDite ty w c a b => .arr #[.str "CDite", ty, w, c, a, b]
  | .fMatch s arms => .arr #[.str "Match", s, arms]
  | .fStructLit ty fields => .arr #[.str "StructLit", ty, fields]
  | .fStructUpdate e f v => .arr #[.str "StructUpdate", e, .str f, v]
  | .fListLit ty values => .arr #[.str "ListLit", ty, values]
  | .fNoneLit ty => .arr #[.str "NoneLit", ty]

def Fixed.tag : Fixed → Tag
  | .fVar .. => .tVar
  | .fConst .. => .tConst
  | .fHole => .tHole
  | .fCtor .. => .tCtor
  | .fSpecFn .. => .tSpecFn
  | .fInt .. => .tInt
  | .fNat .. => .tNat
  | .fTrue => .tTrue
  | .fFalse => .tFalse
  | .fBTrue => .tBTrue
  | .fBFalse => .tBFalse
  | .fUnit => .tUnit
  | .fInfix .. => .tInfix
  | .fNot .. => .tNot
  | .fNeg .. => .tNeg
  | .fBNot .. => .tBNot
  | .fForall .. => .tForall
  | .fExists .. => .tExists
  | .fLet .. => .tLet
  | .fIte .. => .tIte
  | .fDite .. => .tDite
  | .fCIte .. => .tCIte
  | .fCDite .. => .tCDite
  | .fMatch .. => .tMatch
  | .fStructLit .. => .tStructLit
  | .fStructUpdate .. => .tStructUpdate
  | .fListLit .. => .tListLit
  | .fNoneLit .. => .tNoneLit

/-- Only types, application heads, and projection bases need recursive information
for operand classification. Other subterms can be arbitrary raw Ukehi syntax. -/
inductive View where
  | fixed (f : Fixed)
  | ty (c : StatementCarrierSource.Ty)
  | app (h : View) (args : List Json)
  | proj (e : View) (field : String)

def raw : View → Json
  | .fixed f => f.raw
  | .ty c => .arr #[.str "Type", StatementCarriers.raw c]
  | .app h args => .arr #[.str "App", raw h, .arr args.toArray]
  | .proj e f => .arr #[.str "Proj", raw e, .str f]

def flags (t : Tag) (ty h name empty : Bool := false) : Bool × Bool :=
  (atomic t ty h name empty, nameLike t ty h name empty)

def classify : View → Bool × Bool
  | .fixed f => flags f.tag
  | .ty c => flags .tType (StatementCarrierSource.atomic c)
  | .app h args =>
    let child := classify h
    flags .tApp false child.1 child.2 args.isEmpty
  | .proj e _ =>
    let child := classify e
    flags .tProj false child.1 child.2

/-- Depth required by classification. The successful raw print supplies any additional
depth and binder lookups needed to visit the other subterms. -/
def depth : View → Nat
  | .fixed _ => 1
  | .ty c => StatementCarriers.height c
  | .app h _ | .proj h _ => depth h + 1

-- Normalize only the return expression. Each split below follows either a printing
-- error or the next successful operation. The kernel checks the resulting proof.
open Elab Tactic Meta in
local elab "operand_result " h:ident : tactic => withMainContext do
  let id ← getFVarId h
  let some (_,lhs,rhs) := (← inferType (.fvar id)).eq? | throwError "expected a printing equation"
  let result ← withTransparency .all <| whnf lhs
  let goal ← (← getMainGoal).replaceLocalDeclDefEq id (← mkEq result rhs)
  replaceMainGoal [goal]

local syntax "fixed_result " ident : tactic
local macro_rules
  | `(tactic| fixed_result $h:ident) => `(tactic| (operand_result $h; first | (cases $h:ident <;> rfl) | (split at $h:ident <;> fixed_result $h)))

private theorem fixed_result_agrees (f : Fixed) (fuel : Nat) (s t : State) (o : Output)
    (ok : (printerTerm (fuel+1) f.raw).run s = .ok (o,t)) :
    (o.atomic, o.nameLike) = flags f.tag := by
  cases f
  case fVar id =>
    operand_result ok
    cases h : resolve s.scope id with
    | none => rw [h] at ok; contradiction
    | some x => cases x; rw [h] at ok; cases ok; rfl
  case fInt n | fNat n =>
    operand_result ok
    cases h : n.toInt? with
    | none => rw [h] at ok; contradiction
    | some z =>
      rw [h] at ok
      by_cases canon : z.repr = n <;> simp [canon] at ok <;> cases ok <;> rfl
  case fInfix op l r =>
    operand_result ok
    cases h : symbol op with
    | none => rw [h] at ok; contradiction
    | some symbol => rw [h] at ok; fixed_result ok
  all_goals fixed_result ok

private theorem mapped_length (xs : List α) (visit : α → M β) (s t : State) (ys : List β)
    (ok : (xs.mapM visit).run s = .ok (ys,t)) : ys.length = xs.length := by
  induction xs generalizing s ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    change (visit x s >>= _) = _ at ok
    cases hx : visit x s with
    | error err => rw [hx] at ok; contradiction
    | ok pair =>
      obtain ⟨y,s1⟩ := pair
      rw [hx] at ok
      change ((xs.mapM visit).run s1 >>= _) = _ at ok
      cases hr : (xs.mapM visit).run s1 with
      | error err => rw [hr] at ok; contradiction
      | ok pair =>
        obtain ⟨rest,final⟩ := pair
        rw [hr] at ok
        cases ok
        simp [ih s1 rest hr]

/-- Successful printing of any constructor has exactly the two classification bits
computed by Rust, even when arbitrary subterms update the binder counters. -/
theorem term_flags (e : View) (fuel : Nat) (enough : depth e ≤ fuel) (s t : State) (o : Output)
    (ok : (printerTerm fuel (raw e)).run s = .ok (o,t)) : (o.atomic, o.nameLike) = classify e := by
  induction e generalizing fuel s t o with
  | fixed f =>
    cases fuel with
    | zero => contradiction
    | succ d => exact fixed_result_agrees f d s t o ok
  | ty c =>
    cases fuel with
    | zero => contradiction
    | succ d =>
      change (carrier (d+1) (StatementCarriers.raw c)).run s = _ at ok
      rw [StatementCarriers.carrier_agrees c _ enough] at ok
      cases ok
      rfl
  | proj e f ih =>
    cases fuel with
    | zero => contradiction
    | succ d =>
      change (printerTerm d (raw e) s >>= _) = _ at ok
      cases he : printerTerm d (raw e) s with
      | error err => rw [he] at ok; contradiction
      | ok pair =>
        obtain ⟨v,st⟩ := pair
        rw [he] at ok
        have child := ih d (Nat.le_of_succ_le_succ enough) s st v he
        cases ok
        change (v.nameLike,v.nameLike) = ((classify e).2,(classify e).2)
        rw [← child]
  | app h args ih =>
    cases fuel with
    | zero => contradiction
    | succ d =>
      change (printerTerm d (raw h) s >>= _) = _ at ok
      cases hh : printerTerm d (raw h) s with
      | error err => rw [hh] at ok; contradiction
      | ok pair =>
        obtain ⟨head,s1⟩ := pair
        rw [hh] at ok
        change ((args.mapM (printerTerm d)).run s1 >>= _) = _ at ok
        cases ha : (args.mapM (printerTerm d)).run s1 with
        | error err => rw [ha] at ok; contradiction
        | ok pair =>
          obtain ⟨children,final⟩ := pair
          rw [ha] at ok
          have child := ih d (Nat.le_of_succ_le_succ enough) s s1 head hh
          have sized := mapped_length args (printerTerm d) s1 final children ha
          cases ok
          change (children.isEmpty && head.atomic,false) = (args.isEmpty && (classify h).1,false)
          rw [← child]
          have empty : children.isEmpty = args.isEmpty := by
            cases children <;> cases args <;> simp_all
          rw [empty]

/-- The whole operand emitted by the raw printer uses the same Rust wrapper. -/
theorem term_operand (e : View) (fuel : Nat) (enough : depth e ≤ fuel) (s t : State) (o : Output)
    (ok : (printerTerm fuel (raw e)).run s = .ok (o,t)) :
    StatementOperandSource.wrap (classify e).1 (classify e).2 o.text = operand o := by
  rw [← term_flags e fuel enough s t o ok]
  exact StatementOperandRules.wrapper_agrees o

-- An application with no arguments inherits atomicity from its head but is no
-- longer a name. Projecting it consequently changes the next operand's parentheses.
example : classify (.app (.fixed (.fConst "r")) []) = (true,false) := rfl
example : classify (.proj (.app (.fixed (.fConst "r")) []) "f") = (false,false) := rfl
example : classify (.proj (.proj (.fixed (.fConst "r")) "f") "g") = (true,true) := rfl

end NativeProof.StatementOperands
