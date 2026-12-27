import HostHeapOnce
import HostHeapLifting
import HostFiniteInstances

/-! Check the function list of the decoded program against the
    original argument and result predicates. The generator uses
    one fuel value per budget, even for allocating functions.
    All steps and depths remain quantified. -/
namespace Makoto.S1.HostReserve.VC.Package
open Schema Raw.Full HostLive HostBox Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable [Raw.Full.Goal.Meaning] {p : Schema.Program} {a : Input} {obs : Obs}
  {limit : Bool} {bs : List UInt8} {next : Nat}

def promises (args : List Raw.Full.Value) : Contract := fun p f _ t v =>
  Promises p f args t.calls.live.store v

abbrev TestEntry := Schema.Program → Input → Obs → Bool → Contract → Prop

def goals : TestEntry := fun p a obs limit post =>
  conditions p (Bound.atFuel a (Bound.threshold a.budget)) obs limit (Bound.visiblePost post)

def covers (test : TestEntry) (p : Schema.Program) (next : Nat) : Prop :=
  ∀ i (f : Func) (code : Raw.Block), p.fns[i]? = some f → f.body = some code →
    ∀ args, Static.Admissible p f args → Requires p f args → ∀ input,
      (∀ (b : Raw.Budget), 0 < b.depth → ∀ obs w,
        test p ⟨i,args,b,0,next,w,input⟩ obs true (promises args)) ∧
      (f.mayDiverge = false → ∃ depth steps, ∀ b : Raw.Budget,
        0 < b.depth → depth ≤ b.depth → steps ≤ b.steps → ∀ obs w,
        test p ⟨i,args,b,0,next,w,input⟩ obs false (promises args))

def AllGoals (p : Schema.Program) (next : Nat) := covers goals p next
def Correct (p : Schema.Program) (next : Nat) := covers Bound.verified p next

theorem equivalent : AllGoals p next ↔ Correct p next := by
  have eq : goals = Bound.verified := by
    funext p a obs limit post
    exact propext Bound.exactCheck
  unfold AllGoals Correct
  rw [eq]

theorem fromBytes (read : Raw.decodeAll bs = some p) (ok : ∀ next, AllGoals p next) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ ∀ next, Correct p next :=
  ⟨Raw.uniqueAt read,fun n => equivalent.mp (ok n)⟩

omit [Raw.Full.Goal.Meaning] in
theorem weaken {post post' : Contract}
    (impl : ∀ g c z v, post p g c z v → post' p g c z v)
    (ok : satisfies p a obs limit post) : satisfies p a obs limit post' := by
  obtain ⟨depth,f,c,store,idx,start,prepared,all⟩ := ok
  refine ⟨depth,f,c,store,idx,start,prepared,fun o rs => ?_⟩
  have h := all o rs
  dsimp only at h ⊢
  cases result : HostReserve.enter p (actual a o rs) with
  | rejected => rw [result] at h; exact h
  | success => rw [result] at h; exact ⟨h.1,impl _ _ _ _ h.2.1,h.2.2⟩

theorem original {args : List Raw.Full.Value}
    (ok : satisfies p a obs limit (Bridge.unchanged a (Machine.VC.Finite.promise args a.world))) :
    satisfies p a obs limit (Bound.visiblePost (promises args)) := by
  apply weaken _ ok
  rintro g c z v ⟨_,_,⟨_,post⟩,_,_⟩
  exact post

theorem finite (decl : Bridge.declarations p = true)
    (proof : Machine.VC.Finite.settled Machine.VC.conditions p) : AllGoals p next := by
  intro i f code idx body args good pre input
  obtain ⟨safe,returns⟩ := Bridge.extendTable next decl proof i f code idx body args good pre
  constructor
  · intro b pos obs w
    apply functionIff.mpr
    apply original
    exact safe input obs w b pos (Bound.threshold b)
  · intro finite
    obtain ⟨d,t,run⟩ := returns finite input
    refine ⟨d,t,fun b pos room time obs w => ?_⟩
    apply functionIff.mpr
    apply original
    apply run b pos room time (Bound.threshold b) _ obs w
    simp [Raw.rank,Raw.charge,Raw.bill,Raw.cost,Raw.start,Bound.threshold]
    <;> omega

theorem files {rows : List (List Cert.Bytes)}
    (read : Machine.VC.Finite.verifyFiles bs rows = some p)
    (decl : Bridge.declarations p = true) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
      ∀ next, AllGoals p next ∧ Correct p next := by
  obtain ⟨unique,_,_,_,_,proof,_⟩ := Machine.VC.Finite.certified read
  exact ⟨unique,fun _ => ⟨finite decl proof,equivalent.mp (finite decl proof)⟩⟩

theorem octet (next : Nat) :
    AllGoals Cert.Octet.program next ∧ Correct Cert.Octet.program next := by
  have ok : AllGoals Cert.Octet.program next := finite rfl Machine.VC.Finite.octet.2.1
  exact ⟨ok,equivalent.mp ok⟩

theorem escape (next : Nat) :
    AllGoals Raw.Full.Goal.Package.Escape.program next ∧
      Correct Raw.Full.Goal.Package.Escape.program next := by
  have ok : AllGoals Raw.Full.Goal.Package.Escape.program next :=
    finite rfl Machine.VC.Finite.escape.2.1
  exact ⟨ok,equivalent.mp ok⟩

#print axioms octet
#print axioms escape
#print axioms fromBytes
#print axioms files
end Makoto.S1.HostReserve.VC.Package
