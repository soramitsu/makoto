import HostTypedSymbolicBasis
import HostTypedGroupScan
import HostTypedDriverCall

/-! A candidate gives one affine expression for each declaration. A
    symbolic call checks the target, arity and domain. The argument
    expressions are visited recursively, but the callee is not unfolded.
    The budget below concerns syntax depth alone. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


abbrev Table := List Form

def use (p : Schema.Program) (t : Table) (i : Nat) (args : List Form) : Option Form := do
  let g ← p.specFns[i]?
  let f ← t[i]?
  guard (Driver.signature g args.length && Form.allowed args)
  return f.apply args

def arguments (work : Spec → Option Form) : List Spec → Option (List Form)
  | [] => some []
  | e::es => do return (← work e) :: (← arguments work es)

def layer (p : Schema.Program) (t : Table) (env : Vars) (work : Spec → Option Form) :
    Spec → Option Form
  | ⟨.Local i,.MathInt,_⟩ => env i
  | ⟨.Int s,.MathInt,_⟩ => s.toInt?.map Form.constant
  | ⟨.Neg a,.MathInt,_⟩ => do return Form.scale (-1) (← work a)
  | ⟨.Binary op a b,.MathInt,_⟩ => do Form.arithmetic op (← work a) (← work b)
  | ⟨.If ⟨.Binary op a b,.Bool,_⟩ yes no,.MathInt,_⟩ => do
    let bit ← Form.test op (← work a) (← work b)
    work (if bit then yes else no)
  | ⟨.Call j es,.MathInt,_⟩ => do use p t j (← arguments work es)
  | _ => none

def summarize (p : Schema.Program) (t : Table) (env : Vars) : Nat → Spec → Option Form
  | 0 => fun _ => none
  | d+1 => layer p t env (summarize p t env d)

def Law (p : Schema.Program) (t : Table) (M : Meaning) (c : Call) :=
  ∀ {ys : List Int} {f g}, c.2 = ys.map Image.int → p.specFns[c.1]? = some g →
    t[c.1]? = some f → Driver.signature g ys.length = true → Domain ys →
    @Meaning.value M c.1 c.2 = .int (Form.run ys f)

def Prior (p : Schema.Program) (t : Table) (M : Meaning) (u : Groups.Scheme)
    (i : Nat) (ys : List Image) :=
  ∀ c, Groups.Less p u c (i,ys) → Law p t M c

variable {p : Schema.Program} {t : Table} {M : Meaning} {xs : List Int}
    {i j : Nat} {ys : List Image} {args : List Form} {u : Groups.Scheme} {f : Form}
    {v : View} {s : Groups.State} {es : List Spec}

theorem called (d : Domain xs) (prior : Prior p t M u i ys)
    (scope : Groups.Scope p i ys s v) (edge : Groups.edge p u i s j es = true)
    (values : @means M p v es = (args.map (Form.run xs)).map Image.int)
    (ok : use p t j args = some f) :
    @Meaning.value M j (@means M p v es) = .int (Form.run xs f) := by
  simp only [use,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Static.guarded,
    Bool.and_eq_true,Option.some.injEq] at ok
  obtain ⟨g,idx,result,summary,_,⟨signature,allowed⟩,rfl⟩ := ok
  rw [Form.substitution]
  exact prior _ (Groups.earlier (M := M) scope edge) values idx summary
    (by simpa only [List.length_map] using signature) (Form.domain d allowed)

def Preserves (p : Schema.Program) (u : Groups.Scheme) (M : Meaning)
    (i : Nat) (ys : List Image) (xs : List Int) (v : View) (work : Spec → Option Form) :=
  ∀ {s e f}, Groups.Scope p i ys s v → Groups.visit p u i s e = true →
    work e = some f → @mean M p v e = .int (Form.run xs f)

theorem collected {work : Spec → Option Form}
    (ih : Preserves p u M i ys xs v work) (scope : Groups.Scope p i ys s v)
    (visit : Groups.scanArgs p u i s es = true) (ok : arguments work es = some args) :
    @means M p v es = (args.map (Form.run xs)).map Image.int := by
  induction es generalizing args with
  | nil => cases ok; rfl
  | cons e rest next =>
    simp only [arguments,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨a,ha,bs,hb,rfl⟩ := ok
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp visit
    rw [means,ih scope one ha,next more hb,List.map_cons,List.map_cons]

#print axioms called
#print axioms collected
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Symbolic
