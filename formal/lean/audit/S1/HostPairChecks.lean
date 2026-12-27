import HostValuePair
import HostPairEdge
import HostTimedEdges
import HostTimedValues
import HostTreeBound

/-! Transfer both values in evaluation order and reserve sufficient
    time for every branch and block exit in the callee. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {i j : Nat} {f g : Func} {b : Raw.Budget}
  {args : List Full.Value} {input : Calls.Oracle} {obs : Machine.Obs} {w : Effects.World}
  {code body : Block} {rows : List Obligation}

theorem pairChecks {limit : Bool}
    (selected : selection p [i,j] = true) (idx : p.fns[i]? = some f)
    (agree : HostQuestions.Fixed.Agrees p obs)
    (ok : chain p (pairValues j) code = true)
    (initial : ∀ s, Calls.prepare p f args = some s → Wrapper.Pending p f args code s (fun _ => False))
    (fn : p.fns[j]? = some g) (decl : Calls.declared p g = true)
    (ordinary : g.intrinsic = none) (params : g.params = [⟨0,.Value⟩,⟨1,.Value⟩])
    (finite : g.mayDiverge = false) (block : g.body = some body)
    (checked : Static.block p g body (Static.begin g) = some ⟨none,[]⟩)
    (generated : Goal.goals p g = some rows) (valid : ∀ o ∈ rows, o.Valid p)
    (tree : valueTree body = true) :
    Checks [i,j] p i f code args input obs w b limit (allowance (valueCost body) code) (promises args) := by
  apply withEdge selected idx agree ok initial
  intro x next n spine s dst target xs site sp tail world inv found allowed left enough fresh rs resume
  obtain ⟨same,first,second,rfl⟩ := paired allowed
  subst target
  apply timedPairStep selected idx inv found fn decl ordinary params finite block checked
    generated valid (fun _ _ _ _ => treeBound p g _ tree) enough fresh rs
  intro a t b u leftRead rightRead
  obtain ⟨pre,delivered⟩ := Wrapper.valuePair left fn ordinary params leftRead rightRead
  refine ⟨pre,?_⟩
  intro v store out live post sent typed k time
  exact resume out k time (delivered v store out live post sent typed)

#print axioms pairChecks
end Makoto.S1.HostLive.StaticFlow.Sequence
