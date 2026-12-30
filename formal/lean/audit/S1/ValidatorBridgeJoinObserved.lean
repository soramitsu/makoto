import ValidatorBridgeJoinFlags

/-! Only report a matched state. The original static result and all
    bounds evidence remain unchanged. Ghost initialization is part
    of the validator's report and does not create a runtime value. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Interprocedural.Observation
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 4096

open Static

def state (p : Schema.Program) (f : Func) (gs : List Nat) (a b : St) : Option Flow.Init := do
  guard (compatible p f a b)
  let flags := ghostBits f gs b
  return ⟨flags.whole,flags.maybe,a.holes,a.facts,lengths p f a⟩

def pair (p : Schema.Program) (f : Func) (gs : List Nat) :
    Option St → Option St → Option (Option Flow.Init)
  | none,none => some none
  | some a,some b => (state p f gs a b).map some
  | _,_ => none

def history (p : Schema.Program) (f : Func) :
    List Nat → List Exit → List Exit → Option (List (Option Flow.Init))
  | _,[],[] => some []
  | ghosts,(k,a)::xs,(_,b)::ys => do
    let next := match k with | .Ghost (.Let dst _) => dst :: ghosts | _ => ghosts
    let atExit ← pair p f next a b
    return atExit :: (← history p f next xs ys)
  | _,_,_ => none

def collect (p : Schema.Program) (f : Func) (route : Route) (fuel : Nat)
    (body : Block) : Option (List (Option Flow.Init)) := do
  guard (Calls.declared p f)
  let s := Static.begin f
  let start ← state p f [] s s
  let actual ← traceWith (visit p f route) fuel body s
  guard (actual.1.next.isNone && actual.1.exits.isEmpty)
  let observed ← traceWith (observe p f route) fuel body s
  return some start :: (← history p f [] actual.2 observed.2)

variable {p : Schema.Program} {f : Func} {route : Route} {fuel : Nat}
    {gs : List Nat} {body : Block} {a b : St} {r : Flow.Init} {xs ys : List Exit}
    {rows : List (Option Flow.Init)}

theorem recorded (ok : state p f gs a b = some r) :
    (∀ s, Models p f a s ↔ Models p f b s) ∧
    r.whole = (ghostBits f gs b).whole ∧ r.maybe = (ghostBits f gs b).maybe ∧
    r.holes = a.holes ∧ r.variants = a.facts ∧ r.lengths = lengths p f a := by
  simp only [state,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,same,rfl⟩ := ok
  exact ⟨fun _ => equivalent same,rfl,rfl,rfl,rfl,rfl⟩

theorem size (ok : history p f gs xs ys = some rows) :
    rows.length = xs.length ∧ xs.length = ys.length := by
  induction xs generalizing gs ys rows with
  | nil => cases ys <;> cases ok; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rcases x with ⟨k,a⟩
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rcases y with ⟨l,b⟩
      simp only [history,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨_,_,_,tail,rfl⟩ := ok
      exact ⟨congrArg Nat.succ (ih tail).1,congrArg Nat.succ (ih tail).2⟩

theorem complete (ok : collect p f route fuel body = some rows) :
    route.block p f body (Static.begin f) = some ⟨none,[]⟩ ∧
    rows.length = body.length + 1 := by
  simp only [collect,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Bool.and_eq_true,
    Option.isNone_iff_eq_none,List.isEmpty_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,⟨⟨next,outs⟩,exits⟩,run,_,⟨empty,noneAt⟩,_,_,_,tail,rfl⟩ := ok
  change next = none at empty
  change outs = [] at noneAt
  subst next outs
  refine ⟨original run,congrArg Nat.succ ((size tail).1.trans ?_)⟩
  simpa only [List.length_map] using congrArg List.length (aligned run)

#print axioms recorded
#print axioms size
#print axioms complete
end Makoto.S1.ValidatorBridge.Flow.Joins.Interprocedural.Observation
