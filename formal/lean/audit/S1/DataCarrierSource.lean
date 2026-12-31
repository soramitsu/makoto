import DataCarrierPacket

/-! The original Core, a model of its declarations and inhabited
    variables and quantifiers precede any use of the proof method. -/
namespace Makoto.S1.Raw.Full.Goal.Carriers.Live
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi

def inspect (bs : List UInt8) (plan : Ranked.Plan) (depth n : Nat) :
    Option (Schema.Program × Packet × List Nat) := do
  let (p,t,ids) ← Generated.Recursive.Search.check bs plan depth
  guard ((rows t).all (domains p n))
  return (p,t,ids)

variable {bs : List UInt8} {p : Schema.Program} {t : Packet} {ids : List Nat}
    {plan : Ranked.Plan} {depth n : Nat} {s : Method} {c : Claim}

theorem inspected (ok : inspect bs plan depth n = some (p,t,ids)) :
    Generated.Recursive.Search.check bs plan depth = some (p,t,ids) ∧
    ∀ a ∈ rows t, domains p n a = true := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,List.all_eq_true] at ok
  obtain ⟨⟨_,_,_⟩,read,_,all,rfl,rfl,rfl⟩ := ok
  exact ⟨read,all⟩

theorem assurance (ok : inspect bs plan depth n = some (p,t,ids)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ (∃ m, Follows p m) ∧
      (∀ a ∈ rows t, Available p a) ∧
      ∀ s : Method, Unresolved s p t →
        ∀ drivers, Pending p ids drivers ↔ Coverage.Transcript.Obligations p drivers ∧
          Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨check,each⟩ := inspected ok
  obtain ⟨same,_,model,_,route⟩ := Generated.Recursive.source
    (Generated.Recursive.Search.equivalent.mp check)
  exact ⟨same,model,fun _ mem => available (each _ mem),
    fun _ rest => route (publicGoals (exactly.mp rest))⟩

theorem refused (ok : inspect bs plan depth n = some (p,t,ids))
    (hit : c ∈ rows t) (s : Method) :
    s.solve p (weaken (.obligation (refutation (variables c)))) = false := by
  obtain ⟨_,⟨_,facts⟩,_⟩ := assurance ok
  exact cannotProveFalse facts ((inspected ok).2 _ hit) s

theorem sequenceInput (ok : inspect bs plan depth n = some (p,t,ids)) (hit : c ∈ rows t)
    {x : Var} (mem : x ∈ variables c) {ty : Schema.Ty} (kind : x.ty = .Seq ty)
    (xs : List Image) (typed : ∀ d ∈ xs, Fit p false ty d) :
    ∃ ρ, Admits p (variables c) ρ ∧ ρ x.name = .node .list xs := by
  have good := (available ((inspected ok).2 _ hit)).1
  apply good.2.1 x mem
  rw [← declaration,kind,carrier]
  exact .slice (by intro bad; cases bad) typed

theorem correct (ok : inspect bs plan depth n = some (p,t,[])) (done : work s p t = []) :
    ∀ drivers, Coverage.Transcript.Certified bs p drivers :=
  Generated.Recursive.Search.correct (inspected ok).1 (publicGoals (closed done))

#print axioms inspected
#print axioms assurance
#print axioms refused
#print axioms sequenceInput
#print axioms correct
end Makoto.S1.Raw.Full.Goal.Carriers.Live
