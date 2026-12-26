import DataGoalPrelude
import DataGoalGen
import audit.NativeProof.MixedSourceGoal

/-! Obligations as raw terms of the direct certificate checker. `term` answers
    `none` for every form that the raw syntax cannot express with the same
    meaning. `agrees` proves that the other forms keep their meaning. -/
namespace Makoto.S1.Raw.Full.Goal.Cert
open Schema NativeProof
open NativeProof.RawGround (Raw V)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable [Meaning]

abbrev Kind := RawGround.Kind

/-- A raw term with the kind of its value. -/
abbrev Coded := Kind × Raw

def ints (x y : Coded) (k : Kind) (r : Raw) : Option Coded :=
  if x.1 = .integer ∧ y.1 = .integer then some (k,r) else none
def props (x y : Coded) (r : Raw) : Option Coded :=
  if x.1 = .proposition ∧ y.1 = .proposition then some (.proposition,r) else none

/-- Equality needs two data values of one kind. An equality of two formulas is
    refused, because the two languages read it differently (`eqDiffers`). -/
def alike (x y : Coded) (r : Raw) : Option Coded :=
  if x.1 = y.1 ∧ x.1 ≠ .proposition then some (.proposition,r) else none

def binary (op : Op) (x y : Coded) : Option Coded :=
  match op with
  | .add => ints x y .integer (.infixOp .add x.2 y.2)
  | .sub => ints x y .integer (.infixOp .sub x.2 y.2)
  | .mul => ints x y .integer (.infixOp .mul x.2 y.2)
  | .div => ints x y .integer (.infixOp .div x.2 y.2)
  | .mod => ints x y .integer (.infixOp .mod x.2 y.2)
  | .tdiv => ints x y .integer (.app (.const "Int.tdiv") [x.2,y.2])
  | .tmod => ints x y .integer (.app (.const "Int.tmod") [x.2,y.2])
  | .lt => ints x y .proposition (.infixOp .lt x.2 y.2)
  | .le => ints x y .proposition (.infixOp .le x.2 y.2)
  | .gt => ints x y .proposition (.infixOp .gt x.2 y.2)
  | .ge => ints x y .proposition (.infixOp .ge x.2 y.2)
  | .eq => alike x y (.infixOp .eq x.2 y.2)
  | .ne => alike x y (.infixOp .ne x.2 y.2)
  | .and => props x y (.infixOp .and x.2 y.2)
  | .or => props x y (.infixOp .or x.2 y.2)
  | .imp => props x y (.infixOp .imp x.2 y.2)
  | .iff => props x y (.infixOp .iff x.2 y.2)
  | .band | .bor | .bxor => none

def wordName : Op → Option String
  | .band => some "Makoto.band" | .bor => some "Makoto.bor" | .bxor => some "Makoto.bxor" | _ => none

def carrierOf : Ty → Option Kind
  | .Int _ | .MathInt => some .integer
  | .Bool => some .boolean
  | _ => none

/-- The raw form of a term. `ids` gives each binder its raw identity and the
    number is the evaluation depth of the checker. -/
def term (xs : List Var) (ids : Nat → Nat) : Nat → Term → Option Coded
  | 0,_ => none
  | d+1,t => match t with
    | .var (.free i ty) =>
      if xs.any (fun x => x.name = .free i ty) then (carrierOf ty).map fun k => (k,.var (ids i)) else none
    | .int n => if -(2^127) ≤ n ∧ n < 2^127 then some (.integer,.int n) else none
    | .prop b => some (.proposition,.prop b)
    | .node .Bool (.bool b) .nil => some (.boolean,.bool b)
    | .node .Unit .unit .nil => some (.unit,.unit)
    | .bin op a b => do binary op (← term xs ids d a) (← term xs ids d b)
    | .word op w sg a b => do
      let name ← wordName op
      let x ← term xs ids d a
      let y ← term xs ids d b
      if w < 2^32 then ints x y .integer (.app (.const name) [.nat w,.bool sg,x.2,y.2]) else none
    | .not a => do
      let x ← term xs ids d a
      if x.1 = .proposition then some (.proposition,.unary .notP x.2) else none
    | .neg a => do
      let x ← term xs ids d a
      if x.1 = .integer then some (.integer,.unary .neg x.2) else none
    | .bnot a => do
      let x ← term xs ids d a
      if x.1 = .boolean then some (.boolean,.unary .notB x.2) else none
    | .test classical a => do
      let x ← term xs ids d a
      if x.1 = .proposition then
        some (.boolean,.app (.const (if classical then "Makoto.toBool" else "decide")) [x.2]) else none
    | .pow a => do
      let x ← term xs ids d a
      if x.1 = .integer then some (.integer,.app (.const "Makoto.pow2") [x.2]) else none
    | .ite c a b => do
      let q ← term xs ids d c
      let x ← term xs ids d a
      let y ← term xs ids d b
      if q.1 = .proposition ∧ x.1 = y.1 ∧ x.1 ≠ .proposition then some (x.1,.ite .ordinary q.2 x.2 y.2) else none
    | _ => none

/-! The two meanings. -/

/-- The raw value of a term. The kind says whether the term is read as data or
    as a formula. -/
inductive Means : Kind → Image × Prop → V → Prop where
  | integer {n : Int} {P : Prop} : Means .integer (.int n,P) (.z n)
  | boolean {b : Bool} {P : Prop} : Means .boolean (.bool b,P) (.b b)
  | unit {P : Prop} : Means .unit (.unit,P) .unitValue
  | formula {d : Image} {b : Bool} {P : Prop} (same : b = true ↔ P) : Means .proposition (d,P) (.p b)

abbrev raws (d : Nat) (r : Raw) (env : RawGround.Env) : Option V := DirectFormula.original d r env

/-- The environment holds the value of every binder that has a raw kind. -/
def Reads (xs : List Var) (ids : Nat → Nat) (ρ : Valuation) (env : RawGround.Env) : Prop :=
  ∀ x ∈ xs, ∀ k, carrierOf x.ty = some k → ∃ v, env (ids x.id) = some v ∧ ∀ P, Means k (ρ x.name,P) v

variable {p : Program} {xs : List Var} {ids : Nat → Nat} {ρ : Valuation} {env : RawGround.Env} {d : Nat}

theorem Means.integerIs {s : Image × Prop} {v : V} (h : Means .integer s v) : ∃ n, s.1 = .int n ∧ v = .z n := by
  cases h; exact ⟨_,rfl,rfl⟩
theorem Means.booleanIs {s : Image × Prop} {v : V} (h : Means .boolean s v) : ∃ b, s.1 = .bool b ∧ v = .b b := by
  cases h; exact ⟨_,rfl,rfl⟩
theorem Means.formulaIs {s : Image × Prop} {v : V} (h : Means .proposition s v) : ∃ b, (b = true ↔ s.2) ∧ v = .p b := by
  cases h; exact ⟨_,by assumption,rfl⟩

theorem rawInfix {op : RawGround.Infix} {a b : Raw} {u v : V} (left : raws d a env = some u) (right : raws d b env = some v) :
    raws (d+1) (.infixOp op a b) env = match RawGround.early op u with
      | some w => some w
      | none => RawGround.combine (RawGround.evaluator RawGround.sourceInstruction) op u v := by
  change (raws d a env).bind (fun u => match RawGround.early op u with
    | some w => some w
    | none => (raws d b env).bind (RawGround.combine (RawGround.evaluator RawGround.sourceInstruction) op u)) = _
  rw [left]
  simp only [Option.bind_some]
  split
  · rfl
  · rw [right]; rfl

theorem rawNumbers {op : RawGround.Infix} {a b : Raw} {m n : Int} (left : raws d a env = some (.z m))
    (right : raws d b env = some (.z n)) : raws (d+1) (.infixOp op a b) env = RawGround.intSource op m n := by
  rw [rawInfix left right,← RawGround.integer_source]
  cases op <;> rfl

/-- The arguments of an application, in order. -/
abbrev rawArgs (d : Nat) (env : RawGround.Env) (rs : List Raw) : Option (List V) :=
  RawGround.visitArgs (RawGround.evaluator RawGround.sourceInstruction) (fun x => raws d x env) rs

theorem rawMore {a : Raw} {u : V} {rs : List Raw} {vs : List V} (one : raws d a env = some u)
    (more : rawArgs d env rs = some vs) : rawArgs d env (a::rs) = some (u::vs) := by
  change (raws d a env).bind (fun v => (rawArgs d env rs).bind fun vs => some (v::vs)) = _
  rw [one]
  change (rawArgs d env rs).bind _ = _
  rw [more]; rfl

theorem rawOne {a : Raw} {u : V} (one : raws d a env = some u) : rawArgs d env [a] = some [u] := rawMore one rfl
theorem rawTwo {a b : Raw} {u v : V} (one : raws d a env = some u) (two : raws d b env = some v) :
    rawArgs d env [a,b] = some [u,v] := rawMore one (rawOne two)

theorem rawApp {name : String} {rs : List Raw} {vs : List V}
    (args : rawArgs d env rs = some vs) :
    raws (d+1) (.app (.const name) rs) env =
      RawGround.sourceInstruction (RawGround.decode (RawGround.builtin name) vs) := by
  change (rawArgs d env rs).bind _ = _
  rw [args]; rfl

theorem rawPositive {a : Raw} {v : V} (done : raws d a env = some v) : ∃ e, d = e+1 := by
  cases d with
  | zero => cases done
  | succ e => exact ⟨e,rfl⟩

theorem rawNat {n : Int} (fits : 0 ≤ n ∧ n < 2^32) : raws (d+1) (.nat n) env = some (.n n.toNat) := by
  unfold raws DirectFormula.original RawGround.walk
  dsimp only
  rw [if_pos fits]
  rfl

theorem rawInt {n : Int} (fits : -(2^127) ≤ n ∧ n < 2^127) : raws (d+1) (.int n) env = some (.z n) := by
  unfold raws DirectFormula.original RawGround.walk
  dsimp only
  rw [if_pos fits]
  rfl

theorem rawVar {i : Nat} {v : V} (found : env i = some v) : raws (d+1) (.var i) env = some v := by
  unfold raws DirectFormula.original RawGround.walk
  dsimp only
  rw [found]
  rfl

theorem rawWord {a b : Raw} {m n : Int} {w : Nat} {sg : Bool} (small : w < 2^32) (left : raws d a env = some (.z m))
    (right : raws d b env = some (.z n)) :
    rawArgs d env [.nat w,.bool sg,a,b] = some [.n w,.b sg,.z m,.z n] := by
  obtain ⟨e,rfl⟩ := rawPositive left
  have fits : 0 ≤ (w : Int) ∧ (w : Int) < 2^32 := by omega
  exact rawMore (rawNat fits) (rawMore rfl (rawTwo left right))

theorem rawUnary {op : RawGround.Unary} {a : Raw} {u : V} (one : raws d a env = some u) :
    raws (d+1) (.unary op a) env = RawGround.unary (RawGround.evaluator RawGround.sourceInstruction) op u := by
  change (raws d a env).bind _ = _
  rw [one]; rfl

theorem rawIte {c a b : Raw} {q : Bool} {v : V} (test : raws d c env = some (.p q))
    (one : raws d (if q then a else b) env = some v) : raws (d+1) (.ite .ordinary c a b) env = some v := by
  change (raws d c env).bind _ = _
  rw [test]
  change (raws d (if q then a else b) env).bind _ = _
  rw [one]; rfl

/-! Agreement of the operators. -/

theorem Means.data {k : Kind} {x : Image} {P Q : Prop} {v : V} (h : Means k (x,P) v) (data : k ≠ .proposition) :
    Means k (x,Q) v := by
  cases h
  · exact .integer
  · exact .boolean
  · exact .unit
  · exact (data rfl).elim

theorem Means.same {k : Kind} {s t : Image × Prop} {u v : V} (h : Means k s u) (g : Means k t v)
    (data : k ≠ .proposition) : (u = v ↔ s.1 = t.1) ∧ RawGround.carrier u = RawGround.carrier v ∧
      ∀ op, RawGround.early op u = none := by
  cases h <;> cases g <;> first
    | exact (data rfl).elim
    | (refine ⟨by simp [Image.int,Image.bool],rfl,fun o => by cases o <;> rfl⟩)

theorem inverted {x y : Raw} {u v : V} (left : raws d x env = some u) (right : raws d y env = some v)
    (kinds : RawGround.carrier u = RawGround.carrier v) (plain : ∀ op, RawGround.early op u = none) :
    raws (d+1) (.infixOp .eq x y) env = some (.p (decide (u = v))) ∧
      raws (d+1) (.infixOp .ne x y) env = some (.p (!decide (u = v))) := by
  constructor <;> rw [rawInfix left right,plain] <;>
    simp [RawGround.combine,RawGround.evaluator,RawGround.decode,kinds,RawGround.sourceInstruction]

/-- Each binary operator has one meaning in both languages. -/
theorem binaryAgrees {op : Op} {a b : Term} {x y z : Coded} {u v : V} (left : raws d x.2 env = some u)
    (right : raws d y.2 env = some v) (first : Means x.1 (a.sem p ρ) u) (second : Means y.1 (b.sem p ρ) v)
    (made : binary op x y = some z) :
    ∃ w, raws (d+1) z.2 env = some w ∧ Means z.1 ((Term.bin op a b).sem p ρ) w := by
  obtain ⟨j,r⟩ := x
  obtain ⟨k,s⟩ := y
  simp only at left right first second
  cases op <;> simp only [binary,ints,props,alike] at made <;> try contradiction
  all_goals
    split at made <;> try contradiction
    rename_i kinds
    cases made
  case eq | ne =>
    obtain ⟨rfl,data⟩ := kinds
    obtain ⟨iff,carriers,plain⟩ := first.same second data
    have both := inverted left right carriers plain
    first
      | exact ⟨_,both.1,.formula (by simp [iff])⟩
      | exact ⟨_,both.2,.formula (by simp [iff])⟩
  case and | or | imp | iff =>
    obtain ⟨rfl,rfl⟩ := kinds
    obtain ⟨q,qs,rfl⟩ := first.formulaIs
    obtain ⟨t,ts,rfl⟩ := second.formulaIs
    rw [rawInfix left right]
    simp only [Term.sem]
    cases q <;> cases t <;> exact ⟨_,rfl,.formula (by simp [← qs,← ts])⟩
  all_goals
    obtain ⟨rfl,rfl⟩ := kinds
    obtain ⟨m,ms,rfl⟩ := first.integerIs
    obtain ⟨n,ns,rfl⟩ := second.integerIs
  case tdiv | tmod =>
    refine ⟨_,by rw [rawApp (rawTwo left right)]; rfl,?_⟩
    simp only [Term.sem,ms,ns,numeric,Image.numInt]
    exact .integer
  case add | sub | mul | div | mod =>
    refine ⟨_,rawNumbers left right,?_⟩
    simp only [Term.sem,ms,ns,numeric,Image.numInt]
    exact .integer
  case lt | le | gt | ge =>
    refine ⟨_,rawNumbers left right,.formula ?_⟩
    simp only [ms,ns,compared,Image.numInt,decide_eq_true_eq]

theorem Image.boolYes {b : Bool} : (Image.bool b).yes ↔ b = true := by simp [Image.yes,Image.bool]

theorem judgedBool {P : Prop} {b : Bool} (h : b = true ↔ P) : judged P = .bool b := by
  cases b <;> simp_all [judged]

theorem Means.of {k : Kind} {s : Image × Prop} {x : Image} {P : Prop} {v : V} (h : Means k (x,P) v)
    (one : s.1 = x) (two : s.2 = P) : Means k s v := by
  obtain ⟨_,_⟩ := s; cases one; cases two; exact h

/-- A translated term has a raw value, and it is the value of the term. No
    evaluation of a translated term is undefined. -/
theorem agrees {t : Term} {z : Coded} (reads : Reads xs ids ρ env) (made : term xs ids d t = some z) :
    ∃ v, raws d z.2 env = some v ∧ Means z.1 (t.sem p ρ) v := by
  induction d generalizing t z with
  | zero => cases made
  | succ d ih =>
    unfold term at made
    split at made
    · rename_i i ty
      split at made <;> try contradiction
      rename_i inside
      obtain ⟨k,kind,rfl⟩ := Option.map_eq_some_iff.mp made
      obtain ⟨x,member,same⟩ := List.any_eq_true.mp inside
      have same := of_decide_eq_true same
      injection same with same type
      subst same type
      obtain ⟨v,found,means⟩ := reads x member k kind
      exact ⟨v,rawVar found,means _⟩
    · split at made <;> cases made
      rename_i fits
      exact ⟨_,rawInt fits,.integer⟩
    · cases made; exact ⟨_,rfl,.formula Iff.rfl⟩
    · cases made; exact ⟨_,rfl,.boolean⟩
    · cases made; exact ⟨_,rfl,.unit⟩
    · simp only [bind,Option.bind_eq_some_iff] at made
      obtain ⟨x,left,y,right,made⟩ := made
      obtain ⟨u,one,first⟩ := ih left
      obtain ⟨v,two,second⟩ := ih right
      exact binaryAgrees one two first second made
    · rename_i op w sg a b
      simp only [bind,Option.bind_eq_some_iff] at made
      obtain ⟨name,named,⟨j,r⟩,left,⟨k,s⟩,right,made⟩ := made
      split at made <;> try contradiction
      rename_i small
      simp only [ints] at made
      split at made <;> try contradiction
      rename_i kinds
      obtain ⟨rfl,rfl⟩ := kinds
      cases made
      obtain ⟨u,one,first⟩ := ih left
      obtain ⟨v,two,second⟩ := ih right
      obtain ⟨m,ms,rfl⟩ := first.integerIs
      obtain ⟨n,ns,rfl⟩ := second.integerIs
      have args := rawWord (sg := sg) small one two
      cases op <;> simp only [wordName] at named <;> try contradiction
      all_goals
        cases named
        refine ⟨_,by rw [rawApp args]; rfl,?_⟩
        simp only [Term.sem,ms,ns,Image.numInt]
        exact .integer
    · simp only [bind,Option.bind_eq_some_iff] at made
      obtain ⟨⟨k,r⟩,inner,made⟩ := made
      split at made <;> cases made
      rename_i kind; cases kind
      obtain ⟨u,one,first⟩ := ih inner
      obtain ⟨q,qs,rfl⟩ := first.formulaIs
      refine ⟨_,by rw [rawUnary one]; rfl,.formula ?_⟩
      rw [← qs]; cases q <;> simp
    · simp only [bind,Option.bind_eq_some_iff] at made
      obtain ⟨⟨k,r⟩,inner,made⟩ := made
      split at made <;> cases made
      rename_i kind; cases kind
      obtain ⟨u,one,first⟩ := ih inner
      obtain ⟨n,ns,rfl⟩ := first.integerIs
      refine ⟨.z (0-n),by rw [rawUnary one]; rfl,?_⟩
      simp only [Term.sem,ns,Image.numInt]
      rw [show 0-n = -n by omega]
      exact .integer
    · simp only [bind,Option.bind_eq_some_iff] at made
      obtain ⟨⟨k,r⟩,inner,made⟩ := made
      split at made <;> cases made
      rename_i kind; cases kind
      obtain ⟨u,one,first⟩ := ih inner
      obtain ⟨q,qs,rfl⟩ := first.booleanIs
      refine ⟨.b !q,by rw [rawUnary one]; rfl,?_⟩
      simp only [Term.sem,qs]
      rw [judgedBool (b := !q) (by rw [Image.boolYes]; cases q <;> simp)]
      exact .boolean
    · rename_i classical a
      simp only [bind,Option.bind_eq_some_iff] at made
      obtain ⟨⟨k,r⟩,inner,made⟩ := made
      split at made <;> cases made
      rename_i kind; cases kind
      obtain ⟨u,one,first⟩ := ih inner
      obtain ⟨q,qs,rfl⟩ := first.formulaIs
      refine ⟨.b q,by rw [rawApp (rawOne one)]; cases classical <;> rfl,?_⟩
      simp only [Term.sem]
      rw [judgedBool qs]
      exact .boolean
    · simp only [bind,Option.bind_eq_some_iff] at made
      obtain ⟨⟨k,r⟩,inner,made⟩ := made
      split at made <;> cases made
      rename_i kind; cases kind
      obtain ⟨u,one,first⟩ := ih inner
      obtain ⟨n,ns,rfl⟩ := first.integerIs
      refine ⟨_,by rw [rawApp (rawOne one)]; rfl,?_⟩
      simp only [Term.sem,ns,Image.numInt]
      exact .integer
    · simp only [bind,Option.bind_eq_some_iff] at made
      obtain ⟨⟨j,c⟩,test,⟨k,r⟩,left,⟨l,s⟩,right,made⟩ := made
      split at made <;> cases made
      rename_i kinds
      obtain ⟨kind,same,data⟩ := kinds
      cases kind; simp only at same data; subst same
      obtain ⟨u,zero,which⟩ := ih test
      obtain ⟨q,qs,rfl⟩ := which.formulaIs
      obtain ⟨v,one,first⟩ := ih left
      obtain ⟨w,two,second⟩ := ih right
      cases q with
      | true =>
        refine ⟨v,rawIte zero (by simpa using one),?_⟩
        refine (first.data (Q := False) data).of ?_ rfl
        simp [Term.sem,← qs]
      | false =>
        refine ⟨w,rawIte zero (by simpa using two),?_⟩
        refine (second.data (Q := False) data).of ?_ rfl
        simp [Term.sem,← qs]
    · contradiction

#print axioms agrees
end Makoto.S1.Raw.Full.Goal.Cert
