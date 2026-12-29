import HostHeapKeepPost

/-! Select the argument-preserving rule independently for each body.
    Bodies with no source postcondition may also use the ordinary
    vector and box rules. All source preconditions are retained. -/
namespace Makoto.S1.HostReserve.StaticBox.Keep
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable [Raw.Full.Goal.Meaning] {p : Schema.Program} {f : Func} {a : VC.Input}
  {obs : Obs} {bytes : List UInt8} {code : Block} {limit : Bool}

def bounds (p : Schema.Program) (f : Func) (code : Block) : Option (Nat × Nat) :=
  if checked p f code then some (1,code.length)
  else if f.ensures.isEmpty then StaticVec.Line.bounds p f code
  else none

theorem cover {depth cost : Nat}
    (index : p.fns[a.fid]? = some f) (body : f.body = some code)
    (ok : bounds p f code = some (depth,cost)) (good : Static.Admissible p f a.args)
    (time : cost ≤ a.budget.steps) (pos : 0 < a.budget.depth)
    (need : limit = false → depth ≤ a.budget.depth) :
    VC.Package.goals p a obs limit (VC.Package.promises a.args) := by
  unfold bounds at ok
  split at ok
  · rename_i accepted
    cases ok
    exact generated index body accepted good time pos
  split at ok <;> try contradiction
  rename_i empty
  have noPost : f.ensures = [] := List.isEmpty_iff.mp empty
  apply StaticVec.Line.cover index body ok good _ time pos need
  intro _ _ _ _ c member
  simp [noPost] at member

def accepts (p : Schema.Program) : Bool :=
  p.fns.all fun f => match f.body with
    | none => true
    | some code => (bounds p f code).isSome

theorem goals (ok : accepts p = true) (next : Nat) : VC.Package.AllGoals p next := by
  intro i f code idx body args good _ input
  have bound := List.all_eq_true.mp ok f (List.mem_of_getElem? idx)
  simp only [body,Option.isSome_iff_exists,Prod.exists] at bound
  obtain ⟨depth,cost,measured⟩ := bound
  constructor
  · intro b pos obs world
    let a : VC.Input := ⟨i,args,b,0,next,world,input⟩
    apply VC.Bound.exactCheck.mpr
    apply VC.Bound.cover (a := a) cost
    intro steps time
    exact cover (a := VC.Bound.atSteps a steps) idx body measured good time pos
      (by intro h; contradiction)
  · intro _
    refine ⟨depth,cost,?_⟩
    intro b pos room time obs world
    exact cover idx body measured good time pos (fun _ => room)

def verify (bytes : List UInt8) : Option Schema.Program := do
  let p ← Raw.decodeAll bytes
  guard (accepts p = true)
  return p

theorem fromBytes (ok : verify bytes = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    ∀ next, VC.Package.AllGoals p next ∧ VC.Package.Correct p next := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,read,_,yes,rfl⟩ := ok
  exact ⟨Raw.uniqueAt read,fun n => ⟨goals yes n,VC.Package.equivalent.mp (goals yes n)⟩⟩

#print axioms fromBytes
end Makoto.S1.HostReserve.StaticBox.Keep
