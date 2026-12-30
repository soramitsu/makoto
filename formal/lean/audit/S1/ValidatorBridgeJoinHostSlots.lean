import ValidatorBridgeJoinCalls
import DataSubsetCert

/-! A host selection must be closed under its direct calls.
    In either execution model a whole-program request includes
    every original function with a body. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

namespace Interprocedural
open HostLive

def passes (p : Schema.Program) (slots : List Nat) (fuel i : Nat) : Bool :=
  p.fns[i]?.any fun f => acceptsAt p f (.host slots.contains) fuel

def selection (p : Schema.Program) (slots : List Nat) (fuel : Nat) : Bool :=
  !slots.isEmpty && decide slots.Nodup && slots.all (passes p slots fuel)

variable {p : Schema.Program} {f : Func} {allows : Nat → Bool} {fuel i : Nat}
variable {slots : List Nat} {bs : List UInt8}

theorem hostChecked (ok : acceptsAt p f (.host allows) fuel = true) :
    StaticFlow.accepts p f allows = true := by
  obtain ⟨decl,code,body,run⟩ := terminal ok
  change StaticFlow.block p f allows code (Static.begin f) = some ⟨none,[]⟩ at run
  simp only [StaticFlow.accepts,decl,body,run,Bool.true_and]

theorem selected (ok : selection p slots fuel = true) :
    StaticFlow.selection p slots = true := by
  obtain ⟨nonempty,all⟩ := Bool.and_eq_true_iff.mp ok
  refine Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp nonempty).1,List.all_eq_true.mpr ?_⟩
  intro j mem
  obtain ⟨g,found,test⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp all j mem)
  exact (Option.any_eq_true ..).mpr ⟨g,found,hostChecked test⟩

inductive Scope where
  | ordinary
  | host (ids : List Nat)

def bodies (p : Schema.Program) :=
  p.fns.zipIdx.filterMap fun (f,j) => if f.body.isSome then some j else none

def entries (p : Schema.Program) : Scope → List Nat
  | .ordinary => bodies p
  | .host ids => ids

def checked (p : Schema.Program) (fuel : Nat) : Scope → Bool
  | .ordinary => !(bodies p).isEmpty && Ordinary.all p fuel
  | .host ids => selection p ids fuel

def verify (bs : List UInt8) (fuel : Nat) (scope : Scope) (whole : Bool) : Option Schema.Program := do
  let p ← Goal.Subset.readCore bs
  guard (checked p fuel scope && (!whole || (bodies p).all (entries p scope).contains))
  return p

def Safe (p : Schema.Program) (i : Nat) (f : Func) : Scope → Prop
  | .ordinary => Ordinary.Safe p i f
  | .host ids => StaticFlow.ProtectedWith ids.contains p i f

def Closed (p : Schema.Program) : Scope → Prop
  | .ordinary => Calls.accepts Ordinary.rule p = true
  | .host ids => StaticFlow.ClosedCalls p ids.contains

theorem bodySlot : i ∈ bodies p ↔ ∃ g code, p.fns[i]? = some g ∧ g.body = some code := by
  simp only [bodies,List.mem_filterMap,Prod.exists,List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨g,j,idx,keep⟩
    split at keep <;> try contradiction
    cases keep
    exact ⟨g,_,idx,(Option.isSome_iff_exists.mp (by assumption)).choose_spec⟩
  · rintro ⟨g,code,idx,has⟩
    exact ⟨g,i,idx,by simp [has]⟩

variable {scope : Scope} {whole : Bool}

theorem verified (ok : verify bs fuel scope whole = some p) :
    (∀ q, Represents bs q ↔ q = p) ∧ entries p scope ≠ [] ∧ Closed p scope ∧
    (whole = true → ∀ j ∈ bodies p, j ∈ entries p scope) ∧
    ∀ j ∈ entries p scope, ∃ g, p.fns[j]? = some g ∧ g.body.isSome = true ∧ Safe p j g scope := by
  simp only [verify,Goal.Subset.readExact,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Bool.and_eq_true,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨q,read,_,⟨test,all⟩,eq⟩ := ok
  subst q
  have full : whole = true → ∀ j ∈ bodies p, j ∈ entries p scope := by
    intro yes
    simpa only [yes,Bool.not_true,Bool.false_or,List.all_eq_true,List.contains_iff_mem] using all
  refine ⟨uniqueAt read,?_,?_,full,?_⟩
  · cases scope with
    | ordinary => intro empty; simp [entries] at empty; simp [checked,empty] at test
    | host ids => intro empty; simp [entries] at empty; simp [checked,selection,empty] at test
  · cases scope with
    | ordinary => exact Ordinary.accepted (Bool.and_eq_true_iff.mp test).2
    | host ids => exact StaticFlow.closedCalls (selected test)
  · cases scope with
    | ordinary =>
      intro j mem
      obtain ⟨g,code,index,body⟩ := bodySlot.mp mem
      exact ⟨g,index,by simp [body],Ordinary.safe (Bool.and_eq_true_iff.mp test).2 index body⟩
    | host ids => exact (StaticFlow.fromSelection read (selected test)).2

#print axioms hostChecked
#print axioms selected
#print axioms bodySlot
#print axioms verified
end Interprocedural
end Makoto.S1.ValidatorBridge.Flow.Joins
