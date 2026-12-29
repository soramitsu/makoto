import HostTimedEdges
import HostTimedDirect

/-! Carry the caller's deadline through a shared loan. The budget
    reserves enough for the callee and every saved continuation. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {i j N : Nat} {f g : Func} {b : Raw.Budget}
  {args : List Full.Value} {input : Calls.Oracle} {obs : Machine.Obs} {w : Effects.World}
  {code body : Block} {rows : List Obligation}

theorem timedChecks
    (selected : selection p [i,j] = true) (idx : p.fns[i]? = some f)
    (agree : HostQuestions.Fixed.Agrees p obs)
    (ok : chain p (borrow j) code = true)
    (initial : ∀ s, Calls.prepare p f args = some s → Wrapper.Pending p f args code s (fun _ => False))
    (fn : p.fns[j]? = some g) (decl : Calls.declared p g = true)
    (ordinary : g.intrinsic = none) (params : g.params = [⟨0,.Ref⟩])
    (slice : Calls.elems p g 0 = true) (finite : g.mayDiverge = false)
    (block : g.body = some body) (checked : Static.block p g body (Static.begin g) = some ⟨none,[]⟩)
    (generated : Goal.goals p g = some rows) (valid : ∀ o ∈ rows, o.Valid p)
    (uniform : ∀ v, Goal.Suits p g [v] → Goal.Requires p g [v] →
      Bound p g [.block (machine.start body)] (Goal.loaded g [v]) N) :
    Checks [i,j] p i f code args input obs w b false (allowance N code) (promises args) := by
  apply withEdge selected idx agree ok initial
  intro x next n spine s dst target xs site sp tail world inv found allowed left enough fresh rs resume
  obtain ⟨same,l,lo,hi,rfl⟩ := borrowed allowed
  subst target
  apply timedDirectStep selected idx inv found fn decl ordinary params slice finite block checked
    generated valid uniform enough fresh rs
  intro data read
  obtain ⟨pre,delivered⟩ := Wrapper.rangeCall left fn ordinary params read
  refine ⟨pre,?_⟩
  intro v t u live post sent typed k time
  exact resume u k time (delivered v t u live post sent typed)

#print axioms timedChecks
end Makoto.S1.HostLive.StaticFlow.Sequence
