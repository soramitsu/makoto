import HostHeapSeriesGoals

/-! The package theorem checks all defined functions of the decoded
    Core. Safety covers all positive depths, all step and fuel limits and
    every sequence of host replies and fallible allocation answers. -/
namespace Makoto.S1.HostReserve.StaticBox.Series
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable [Raw.Full.Goal.Meaning] {p : Schema.Program} {bytes : List UInt8}

def Table (p : Schema.Program) :=
  ∀ (i : Nat) (f : Func) (code : Block), p.fns[i]? = some f → f.body = some code →
    ∃ cost, measure p f = some cost ∧
      ∀ args, Static.Admissible p f args → Raw.Full.Goal.Requires p f args → Clauses p f args

theorem goals (ok : Table p) (next : Nat) : VC.Package.AllGoals p next := by
  intro i f code idx body args good pre input
  obtain ⟨cost,measuredOk,post⟩ := ok i f code idx body
  have clauses := post args good pre
  constructor
  · intro b pos obs world
    let a : VC.Input := ⟨i,args,b,0,next,world,input⟩
    apply VC.Bound.exactCheck.mpr
    apply VC.Bound.cover (a := a) cost
    intro steps time
    exact generate (a := VC.Bound.atSteps a steps) idx body measuredOk good clauses time pos (by intro h; contradiction)
  · intro _
    refine ⟨depthFor code cost,cost,?_⟩
    intro b pos depth time obs world
    exact generate idx body measuredOk good clauses time pos (fun _ => depth)

theorem certifiedTable (read : Raw.decodeAll bytes = some p) (ok : Table p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
      ∀ next, VC.Package.AllGoals p next ∧ VC.Package.Correct p next :=
  ⟨Raw.uniqueAt read,fun n => ⟨goals ok n,VC.Package.equivalent.mp (goals ok n)⟩⟩

/-- The fully automatic case has no source clauses on executable bodies.
    Any nonempty list requires the separate table proof above. -/
def accepts (p : Schema.Program) : Bool :=
  p.fns.all fun f => f.body.isNone ||
    (f.requires.isEmpty && f.ensures.isEmpty && (measure p f).isSome)

theorem table (ok : accepts p = true) : Table p := by
  intro i f code idx body
  have checked := List.all_eq_true.mp ok f (List.mem_of_getElem? idx)
  simp only [body,Option.isNone_some,Bool.false_or,Bool.and_eq_true,List.isEmpty_iff,
    Option.isSome_iff_exists] at checked
  obtain ⟨⟨_,none⟩,n,scanOk⟩ := checked
  refine ⟨n,scanOk,?_⟩
  intro args _ _ m v _ _ c member
  simp [none] at member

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
  exact certifiedTable read (table yes)

end Makoto.S1.HostReserve.StaticBox.Series
