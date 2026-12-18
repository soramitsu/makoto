import CoreBytes

/- Decoding and independent rules-2 goal reconstruction for a family of
   checked u32 additions with two symbolic inputs. The bounds constant and
   both operand slots are read from Core. There are no unfolding equations,
   imported library declarations or deferred assumptions in this fragment. -/
namespace Makoto.S1.Production

open NativeProof.CoreJson Windows

structure Program where
  lhs : Bool
  rhs : Bool
  limit : Nat
  limitFits : 5 ≤ limit
  deriving DecidableEq

-- The first and second argument slots respectively.
def arg (slot : Bool) (x y : Int) : Int := if slot then y else x

def Program.eval (p : Program) (x y : Int) := arg p.lhs x y + arg p.rhs x y

def wf (v : Int) : Prop := 0 ≤ v ∧ v ≤ 4294967295

def Pre (p : Program) (x y : Int) : Prop := wf x ∧ wf y ∧ x + y ≤ (p.limit : Int)

def Post (x y t : Int) : Prop := t = x + y

def AllGoals (p : Program) : Prop :=
  (∀ x y, Pre p x y → wf (p.eval x y)) ∧
    (∀ x y t, Pre p x y → t = p.eval x y → wf t → Post x y t)

-- Check the complete declaration inventory, typed clauses and statement
-- structure. Only span fields are excluded from the structural comparison.
-- Those fields are still present in the byte-serialization theorem.
private def strip : Nat → J → Option J
  | 0, _ => none
  | k+1, .arr xs => return .arr (← xs.mapM (strip k))
  | k+1, .obj xs => do
      let entries ← (xs.filter fun e => e.1 != "span").mapM fun (key,v) => do
        return (key, ← strip k v)
      return .obj entries
  | _+1, j => some j

private def tag (key : String) (payload : J) := J.obj [(key, payload)]
private def uint := tag "Int" (.str "U32")
private def localDecl (origin ty : J) := J.obj
  [("ghost", .bool false), ("mutable", .bool false), ("origin", origin), ("ty", ty)]
private def paramDecl (name : String) (ty : J) :=
  localDecl (tag "Source" (.obj [("name", .str name), ("shadow", .nat 0)])) ty
private def param (i : Nat) := J.obj [("local", .nat i), ("mode", .str "Value")]
private def fn (name : String) (isPublic : Bool) (locals params pre post : List J) (ty body : J)
    (builtin : Option String := none) := J.obj [
  ("body", body), ("decreases", .arr []),
  ("effects", .arr (if builtin.isSome then [.str "Io"] else [])), ("ensures", .arr post),
  ("intrinsic", (builtin.map J.str).getD .nil), ("locals", .arr locals),
  ("name", .obj [("module", .str (if builtin.isSome then "@builtin" else "main")), ("name", .str name)]),
  ("params", .arr params), ("public", .bool isPublic), ("requires", .arr pre),
  ("ret", ty), ("test", .bool false)]

private def printFn (name kind : String) (ty : Option J) :=
  fn name true ((ty.map fun t => [paramDecl "x" t]).getD []) (if ty.isSome then [param 0] else [])
    [] [] (.str "Unit") .nil (some kind)

private def clause (prop : J) := J.obj [("origin", .str "SpecFile"), ("prop", prop)]
private def typed (kind ty : J) := J.obj [("kind", kind), ("ty", ty)]
private def liftWord (k : J) := typed (tag "Lift" (typed k uint)) (.str "MathInt")
private def binary (op : String) (x y ty : J) := typed (tag "Binary" (.arr [.str op,x,y])) ty
private def stmt (site : Nat) (op : String) (data : J) :=
  J.obj [("kind", tag op data), ("site", .nat site)]
private def copy (i : Nat) := tag "Copy" (.nat i)

private def sealedExample (name outcome : String) (positive : Bool) : J :=
  let literal := fun n => typed (tag "Int" (.str n)) uint
  let input := fun n => J.obj [("after", .nil), ("before", literal n)]
  .obj [("args", .arr [input "2", input "3"]), ("callee", .nat 5),
        ("name", .obj [("module", .str "main"), ("name", .str name)]),
        ("outcome", literal outcome), ("positive", .bool positive)]

private def skeleton (p : Program) : J :=
  let sum := binary "Add" (liftWord (tag "Local" (.nat 0))) (liftWord (tag "Local" (.nat 1))) (.str "MathInt")
  let bound := typed (tag "Int" (.str (toString p.limit))) (.str "MathInt")
  let pre := clause (binary "Le" sum bound (.str "Bool"))
  let post := clause (binary "Eq" (liftWord (.str "Result")) sum (.str "Bool"))
  let rv := tag "Binary" (.obj [("lhs", copy p.lhs.toNat), ("op", .str "Add"), ("rhs", copy p.rhs.toNat)])
  let add := fn "add" true
    [paramDecl "x" uint, paramDecl "y" uint, localDecl (tag "Temp" (.nat 0)) uint]
    [param 0, param 1] [pre] [post] uint
    (.arr [stmt 0 "Let" (.obj [("dst", .nat 2), ("rv", rv)]), stmt 1 "Return" (tag "value" (copy 2))])
  let main := fn "main" false [] [] [] [] (.str "Unit") (.arr [stmt 0 "Return" (tag "value" .nil)])
  let fns := [printFn "print_int" "PrintInt" (some (tag "Int" (.str "I64"))),
              printFn "print_uint" "PrintUint" (some (tag "Int" (.str "U64"))),
              printFn "print_bool" "PrintBool" (some (.str "Bool")),
              printFn "print_str" "PrintStr" none, printFn "println" "Println" none, add, main]
  let examples := [sealedExample "@example1" "5" true, sealedExample "@example2" "6" false]
  .obj [("consts", .arr []), ("entry", .nat 6), ("examples", .arr examples),
        ("files", .arr [.str "src/main.mkt", .str "src/main.spec.mkt"]), ("fns", .arr fns),
        ("lemmas", .arr []), ("package", .str "arith"), ("spec_fns", .arr []), ("types", .arr [])]

private def slot (j : J) : Option Bool := do
  let .nat i ← field j "Copy" | none
  guard (i ≤ 1)
  return i == 1

private def candidate (j : J) : Option Program := do
  let .arr fs ← field j "fns" | none
  let f ← fs[5]?
  let .arr [first,_] ← field f "body" | none
  let binding ← field (← field first "kind") "Let"
  let op ← field (← field binding "rv") "Binary"
  let .arr [req] ← field f "requires" | none
  let .arr [_,_,bound] ← field (← field (← field req "prop") "kind") "Binary" | none
  let .str limit ← field (← field bound "kind") "Int" | none
  let .nat n ← parse limit | none
  if h : 5 ≤ n then
    return Program.mk (← slot (← field op "lhs")) (← slot (← field op "rhs")) n h
  else none

def decode (j : J) : Option Program := do
  let p ← candidate j
  let actual ← CoreBytes.encode 64 (← strip 64 j)
  guard (CoreBytes.encode 64 (skeleton p) == some actual)
  return p

theorem decoded_shape {j : J} {p : Program} (h : decode j = some p) :
    strip 64 j = some (skeleton p) := by
  unfold decode at h
  obtain ⟨q, _, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨body, bodyEq, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨bytes, encoded, rest⟩ := Option.bind_eq_some_iff.mp rest
  by_cases ok : CoreBytes.encode 64 (skeleton q) = some bytes
  · have e : q = p := by simpa [guard, ok] using rest
    subst q
    exact bodyEq.trans (congrArg some (CoreBytes.encode_injective encoded ok))
  · simp [guard, ok] at rest
    contradiction

-- Scope is represented by binder position rather than by preferred
-- spelling. The observer checks the Int carriers and exports all binders.
inductive Expr where
  | var (index : Fin 3)
  | int (n : Nat)
  | add (x y : Expr)
  deriving DecidableEq

inductive Fact where
  | le (x y : Expr)
  | eq (x y : Expr)
  | both (x y : Fact)
  | neg (p : Fact)
  deriving DecidableEq

structure Goal where
  id : String
  kind : String
  binders : List String
  hyps : List Fact
  claim : Fact
  deriving DecidableEq

def Expr.eval (x y t : Int) : Expr → Int
  | .var n => if n.val = 0 then x else if n.val = 1 then y else t
  | .int k => k
  | .add a b => a.eval x y t + b.eval x y t

def Fact.holds (x y t : Int) : Fact → Prop
  | .le a b => a.eval x y t ≤ b.eval x y t
  | .eq a b => a.eval x y t = b.eval x y t
  | .both a b => a.holds x y t ∧ b.holds x y t
  | .neg f => ¬ f.holds x y t

def Goal.valid (g : Goal) : Prop :=
  ∀ x y t, (∀ h ∈ g.hyps, h.holds x y t) → g.claim.holds x y t

def Valid (goals : List Goal) : Prop := ∀ g ∈ goals, g.valid

private def within (e : Expr) : Fact := .both (.le (.int 0) e) (.le e (.int 4294967295))
private def useArg (slot : Bool) : Expr := .var (if slot then 1 else 0)

private def symbolic (p : Program) : List Goal :=
  let x := Expr.var 0
  let y := Expr.var 1
  let t := Expr.var 2
  let sum := Expr.add (useArg p.lhs) (useArg p.rhs)
  let args := ["x0_x", "x0_y"]
  let pre := [within x, within y, Fact.le (.add x y) (.int p.limit)]
  [⟨"main::add#s0.overflow.1", "overflow", args, pre, within sum⟩,
   ⟨"main::add#s1.postcondition.1", "postcondition", args ++ ["t0_0"],
    pre ++ [.eq t sum, within t], .eq t (.add x y)⟩]

private def casesFor (p : Program) (id : String) (n : Nat) (positive : Bool) : List Goal :=
  let x := Expr.int 2
  let y := Expr.int 3
  let t := Expr.int n
  let post := Fact.eq t (.add x y)
  let g := fun i f => Goal.mk ("main::@example" ++ id ++ "#d.example." ++ i) "example" [] [] f
  [g "1" (.both (within x) (.both (within y) (within t))),
   g "2" (.le (.add x y) (.int p.limit)),
   g "3" (if positive then post else .neg post)]

def generate (p : Program) : List Goal :=
  symbolic p ++ casesFor p "1" 5 true ++ casesFor p "2" 6 false

private theorem evalArg (slot : Bool) (x y t : Int) :
    (useArg slot).eval x y t = arg slot x y := by cases slot <;> rfl

private theorem within_iff (e : Expr) (x y t : Int) :
    (within e).holds x y t ↔ wf (e.eval x y t) := by rfl

private theorem valid_symbolic (p : Program) : Valid (symbolic p) ↔ AllGoals p := by
  simp [symbolic, Valid, Goal.valid, within_iff, Fact.holds, Expr.eval, evalArg,
        AllGoals, Pre, Post, Program.eval]

private theorem valid_append (xs ys : List Goal) : Valid (xs ++ ys) ↔ Valid xs ∧ Valid ys := by
  simp [Valid, or_imp, forall_and]

-- Sound for every supported pair of slots and every bound that permits
-- the two sealed examples. The result equation cannot enter the context
-- of the overflow goal.
theorem valid_iff (p : Program) : Valid (generate p) ↔ AllGoals p := by
  have bound := p.limitFits
  have pos : Valid (casesFor p "1" 5 true) := by
    simp [Valid, casesFor, Goal.valid, within_iff, wf, Fact.holds, Expr.eval]
    omega
  have neg : Valid (casesFor p "2" 6 false) := by
    simp [Valid, casesFor, Goal.valid, within_iff, wf, Fact.holds, Expr.eval]
    omega
  rw [generate, valid_append, valid_append, valid_symbolic, and_iff_left pos, and_iff_left neg]

-- Independent spellings of the accepted Ukehi subset.
private def Expr.render (names : List String) : Expr → String
  | .var i => names[i.val]?.getD "?"
  | .int n => "(" ++ toString n ++ " : Int)"
  | .add a b => "(" ++ a.render names ++ " + " ++ b.render names ++ ")"

private def Fact.render (names : List String) : Fact → String
  | .le a b => a.render names ++ " ≤ " ++ b.render names
  | .eq a b => a.render names ++ " = " ++ b.render names
  | .both a b => "(" ++ a.render names ++ ") ∧ (" ++ b.render names ++ ")"
  | .neg f => "¬(" ++ f.render names ++ ")"

def Goal.render (g : Goal) : String :=
  let vars := String.intercalate " " (g.binders.map fun v => "(" ++ v ++ " : Int)")
  let facts := String.join (g.hyps.zipIdx.map fun (h, i) =>
    "(h" ++ toString (i+1) ++ " : " ++ h.render g.binders ++ ") →\n  ")
  let pre := if g.binders.isEmpty then "" else "∀ " ++ vars ++ ",\n  "
  pre ++ facts ++ g.claim.render g.binders

structure Inventory where
  rules : Nat
  goals : List Goal
  statements : List String
  deriving DecidableEq

def reconstruct (p : Program) : Inventory :=
  let goals := generate p
  ⟨2, goals, goals.map Goal.render⟩

theorem check {p : Program} {inventory : Inventory}
    (matchesGoals : inventory = reconstruct p) :
    Valid inventory.goals ↔ AllGoals p := by
  rw [matchesGoals]
  exact valid_iff p

end Makoto.S1.Production
