import HostValueJoin
import HostScalarEdge
import HostTimedEdges
import HostTimedValue
import HostValueTiming

/-! A straight-line ordinary function can take a value from a host
    caller, consume it and give back the result to its exact destination. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {i j : Nat} {f g : Func} {b : Raw.Budget}
  {args : List Full.Value} {input : Calls.Oracle} {obs : Machine.Obs} {w : Effects.World}
  {code body : Block} {rows : List Obligation}

theorem valueChecks {limit : Bool}
    (selected : selection p [i,j] = true) (idx : p.fns[i]? = some f)
    (agree : HostQuestions.Fixed.Agrees p obs)
    (ok : chain p (byValue j) code = true)
    (initial : ∀ s, Calls.prepare p f args = some s → Wrapper.Pending p f args code s (fun _ => False))
    (fn : p.fns[j]? = some g) (decl : Calls.declared p g = true)
    (ordinary : g.intrinsic = none) (params : g.params = [⟨0,.Value⟩])
    (finite : g.mayDiverge = false) (block : g.body = some body)
    (checked : Static.block p g body (Static.begin g) = some ⟨none,[]⟩)
    (generated : Goal.goals p g = some rows) (valid : ∀ o ∈ rows, o.Valid p)
    (line : valueLine body = true) :
    Checks [i,j] p i f code args input obs w b limit (allowance body.length code) (promises args) := by
  apply withEdge selected idx agree ok initial
  intro x next n spine s dst target xs site sp tail world inv found allowed left enough fresh rs resume
  obtain ⟨same,op,rfl⟩ := valued allowed
  subst target
  apply timedValueStep selected idx inv found fn decl ordinary params finite block checked
    generated valid (fun _ _ _ => valueBound p g _ line) enough fresh rs
  intro data t read
  obtain ⟨pre,delivered⟩ := Wrapper.valueCall left fn ordinary params read
  refine ⟨pre,?_⟩
  intro v store u live post sent typed k time
  exact resume u k time (delivered v store u live post sent typed)

#print axioms valueChecks
end Makoto.S1.HostLive.StaticFlow.Sequence
