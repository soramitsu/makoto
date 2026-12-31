import HostTypedDriverOps

/-! Enter a specification only through a checked, full integer
    parameter list. An evaluator that may decline is adequate when every value
    it returns agrees with the original definition in every model. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


abbrev Run := View → Spec → Option Int

def signature (g : SpecFn) (arity : Nat) : Bool :=
  decide (g.ret = .MathInt ∧ g.body.ty = .MathInt ∧ g.params.length = arity ∧
    g.params = List.range g.locals.length) && g.requires.isEmpty &&
    g.locals.all (fun l => decide (l.ty = .MathInt))

def invoke (p : Schema.Program) (run : Run) (i : Nat) (xs : List Int) : Option Int := do
  let g ← p.specFns[i]?
  guard (signature g xs.length)
  run (.given g (xs.map Image.int)) g.body

def inputs (run : Run) (v : View) : List Spec → Option (List Int)
  | [] => some []
  | a :: tail => do return (← run v a) :: (← inputs run v tail)

def Faithful (p : Schema.Program) (M : Meaning) (run : Run) : Prop :=
  ∀ {v e x}, run v e = some x → @mean M p v e = .int x

variable {p : Schema.Program} {M : Meaning} {run : Run}

theorem invoked (eqs : Follows p M) (ih : Faithful p M run) {i : Nat} {xs : List Int}
    {z : Int} (ok : invoke p run i xs = some z) :
    @Meaning.value M i (xs.map Image.int) = .int z := by
  simp only [invoke,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨g,idx,_,_,hit⟩ := ok
  exact (eqs i g _ idx).1.trans (ih hit)

theorem supplied (ih : Faithful p M run) {v : View} {es : List Spec} {xs : List Int}
    (ok : inputs run v es = some xs) : @means M p v es = xs.map Image.int := by
  induction es generalizing xs with
  | nil => cases ok; rfl
  | cons a rest next =>
    simp only [inputs,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨x,first,ys,later,rfl⟩ := ok
    rw [means,ih first,next later,List.map_cons]

#print axioms invoked
#print axioms supplied
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver
