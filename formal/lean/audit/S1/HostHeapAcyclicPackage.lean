import HostHeapAcyclicGoals

/-! Discharge the unchanged universal allocation contract. The same
    finite table must contain every definition with a body, even one
    that is never called by the entry point. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Acyclic
open Unwind (merged joined)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def row (p : Schema.Program) (ids : List Nat) (depth i : Nat) (f : Func) : Bool :=
  f.body.all fun code =>
    decide (i ∈ ids) && signature p f &&
    (((cost p depth code).isSome && f.ensures.all (Across.sameLength f)) ||
      (f.mayDiverge && f.ensures.isEmpty))

def accepts (p : Schema.Program) (ids : List Nat) (patience depth : Nat) : Bool :=
  Bridge.declarations p && GateRaw.Drive.bodyless p && Apart.check p ids patience depth &&
    p.fns.zipIdx.all fun (f,i) => row p ids depth i f

def verify (bytes : List UInt8) (ids : List Nat) (patience depth : Nat) : Option Schema.Program := do
  let p ← Raw.decodeAll bytes
  guard (accepts p ids patience depth)
  return p

variable [Raw.Full.Goal.Meaning] {p : Schema.Program} {bytes : List UInt8}
    {ids : List Nat} {patience depth : Nat}

def Table (p : Schema.Program) (ids : List Nat) (depth : Nat) : Prop :=
  ∀ i f code, p.fns[i]? = some f → f.body = some code →
    i ∈ ids ∧ signature p f = true ∧
    ∀ args, Static.Admissible p f args → Raw.Full.Goal.Requires p f args →
      (∃ n, cost p depth code = some n ∧ Clauses p f args) ∨
        (f.mayDiverge = true ∧ f.ensures.isEmpty = true)

theorem goals (decl : Bridge.declarations p = true) (hosts : GateRaw.Drive.bodyless p = true)
    (scan : Apart.check p ids patience depth = true) (ok : Table p ids depth) (next : Nat) :
    VC.Package.AllGoals p next := by
  intro i f code index fn args good pre input
  obtain ⟨mem,types,rows⟩ := ok i f code index fn
  have proved (obs : Obs) (n : Nat) := Apart.issued obs scan n mem index
  rcases rows args good pre with ⟨n,shape,claims⟩ | ⟨diverges,plain⟩
  · let test := fun w => (⟨i,args,budget n,0,next,w,input⟩ : VC.Input)
    have rectangle (obs : Obs) (w : Effects.World) (b : Budget) (pos : 0 < b.depth) :=
      VC.Depth.rectangle (a := test w) (obs := obs) (post := VC.Package.promises args)
        decl hosts (VC.Depth.promises args)
        (generated index fn shape (proved obs (n+1)) good types claims rfl) b pos
    constructor
    · intro b pos obs w
      exact VC.Bound.exactCheck.mpr (rectangle obs w b pos).1
    intro _
    refine ⟨n+2,n+1,?_⟩
    intro b pos enough time obs w
    exact VC.Bound.exactCheck.mpr ((rectangle obs w b pos).2 enough time)
  · constructor
    · intro b pos obs w
      exact safe index good types (proved obs) decl hosts plain pos
    intro total
    rw [diverges] at total
    contradiction

theorem certified (ok : verify bytes ids patience depth = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
      ∀ next, VC.Package.AllGoals p next ∧ VC.Package.Correct p next := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
    Option.some.injEq,accepts,Bool.and_eq_true] at ok
  obtain ⟨p,read,_,⟨⟨⟨decl,hosts⟩,scan⟩,rows⟩,rfl⟩ := ok
  have table : Table p ids depth := by
    intro i f code index fn
    have pass := List.all_eq_true.mp rows (f,i) (List.mk_mem_zipIdx_iff_getElem?.mpr index)
    simp only [row,fn,Option.all_some,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      Option.isSome_iff_exists] at pass
    obtain ⟨⟨mem,types⟩,ok⟩ := pass
    refine ⟨mem,types,fun args good _ => ?_⟩
    rcases ok with ⟨⟨n,shape⟩,proof⟩|fallback
    · exact .inl ⟨n,shape,contracts good proof⟩
    exact .inr fallback
  have all := goals decl hosts scan table
  exact ⟨Raw.uniqueAt read,fun n => ⟨all n,VC.Package.equivalent.mp (all n)⟩⟩

#print axioms goals
#print axioms certified
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Acyclic
