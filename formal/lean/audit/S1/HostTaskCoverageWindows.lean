import HostTaskCoverageDeclared
import WindowsContracts

/-! Check the declaration table as well as each body. A route with
    a proof of the bodies alone cannot skip a new lemma, specification
    or example. All conclusions use the program returned by the byte reader. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open WindowsContracts

def supplements (p : Schema.Program) : Route → Bool
  | .defined _ => true
  | .crypto => p.lemmas.isEmpty
  | .tls | .arrays _ => p.specFns.isEmpty && p.lemmas.isEmpty
  | _ => ExampleGoals.Scalar.declarations p

def release (bs : List UInt8) (r : Route) : Option Schema.Program := do
  let program ← WindowsContracts.verify bs r
  guard (supplements program r)
  return program

variable {r : Route}

theorem accepted (ok : release bs r = some p) :
    WindowsContracts.verify bs r = some p ∧ supplements p r = true := by
  simp only [release,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,pass,_,more,rfl⟩ := ok
  exact ⟨pass,more⟩

variable [m : Meaning]

theorem examplesOnly (none : (p.specFns.isEmpty && p.lemmas.isEmpty) = true)
    (all : ExampleGoals.Scalar.Verified p) : HostReserve.VC.Package.Declarations p := by
  simp only [Bool.and_eq_true,List.isEmpty_iff] at none
  exact ⟨fun i h => by simp [none.1] at h,fun i h => by simp [none.2] at h,all⟩

theorem literals (ok : ExampleGoals.Scalar.declarations p = true) :
    HostReserve.VC.Package.Declarations p := by
  obtain ⟨none,valid⟩ := Bool.and_eq_true_iff.mp ok
  exact examplesOnly none (ExampleGoals.Scalar.verified valid)

theorem projections (read : Raw.decodeAll bs = some p)
    (ok : CryptoRun.verifyBytes bs = true) (empty : p.lemmas.isEmpty = true) :
    HostReserve.VC.Package.Declarations p := by
  obtain ⟨q,unique,_,xs,rows,_⟩ := CryptoRun.certified ok
  cases (unique p).mp (Raw.represents read)
  refine ⟨?_,fun i h => by simp [List.isEmpty_iff.mp empty] at h,xs.examples.valid⟩
  intro i inside
  obtain ⟨s,q,row⟩ := rows.each i inside
  refine ⟨[q],row.generated,?_⟩
  intro target member
  cases List.mem_singleton.mp member
  exact row.valid

theorem completeDeclarations (eqs : Raw.Full.Goal.Follows p m) (ok : release bs r = some p) :
    HostReserve.VC.Package.Declarations p := by
  obtain ⟨pass,extra⟩ := accepted ok
  obtain ⟨read,valid,_⟩ := WindowsContracts.decoded pass
  cases r with
  | defined d => exact WindowsContracts.declarations eqs pass
  | arrays rows => exact examplesOnly extra (WindowsContracts.arrayExamples pass)
  | crypto => exact projections read valid extra
  | tls =>
    obtain ⟨q,unique,bundle,_⟩ := TlsWhole.certified valid
    cases (unique p).mp (Raw.represents read)
    exact examplesOnly extra bundle.examples.valid
  | gate | files | scalar _ | heap | octet => exact literals extra

omit [Meaning] in
theorem windows (ok : release bs r = some p) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    ∀ drivers, Obligations p drivers ∧ Certified bs p drivers := by
  have pass := (accepted ok).1
  have dec := (WindowsContracts.decoded pass).1
  have orig : HostReserve.VC.Package.Certified bs p := by
    refine ⟨Raw.uniqueAt dec,WindowsContracts.modeled pass,?_⟩
    intro model eqs
    refine ⟨@completeDeclarations _ _ _ model eqs ok,?_⟩
    intro next
    have goals := @WindowsContracts.goals model bs r p eqs pass next
    exact ⟨goals,HostReserve.VC.Package.equivalent.mp goals⟩
  exact ⟨Raw.uniqueAt dec,preservePackage dec orig⟩


#print axioms accepted
#print axioms examplesOnly
#print axioms literals
#print axioms projections
#print axioms completeDeclarations
#print axioms windows
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage
