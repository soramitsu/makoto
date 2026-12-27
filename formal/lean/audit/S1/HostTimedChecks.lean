import HostTimeAllowance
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
  let H := allowance N code
  let I := timed p j f i args b input N H
  refine ⟨timedExtend p I H,?_,?_,?_⟩
  · intro s prep
    left
    apply restart
    · rw [machine.init]
      exact ok
    · trivial
    · rw [machine.init]
      exact initial s prep
    · simp [machine.init,room,H,allowance,ticks,pendingTicks]
  · rintro _ c m u _ (here | child)
    · exact hasTime here
    · exact child.time
  intro c m world inv state fresh rs
  rcases state with ⟨h,here,has⟩ | child
  · rcases single selected idx agree inv here fresh rs with done | transfer
    · exact timedStep (fun _ _ _ proof => Or.inl proof) has done
    obtain ⟨x,n,s,spine,dst,target,xs,site,span,tail,rfl,rfl,rest,allow,ready,stack,left⟩ := transfer
    obtain ⟨same,l,lo,hi,rfl⟩ := borrowed allow
    subst target
    obtain ⟨next,found,after⟩ := unroll rest
    rw [rest] at left
    have len : n + (paths max tail (pendingTicks max spine) + 1) ≤ h := by
      obtain ⟨y,k,_,stack',eq,_,length,_⟩ := here
      simp only [pos,Raw.Config.mk.injEq,Raw.Frame.mk.injEq,List.cons.injEq,Raw.Cont.block.injEq] at eq
      obtain ⟨⟨_,⟨rfl,rfl⟩,_⟩,_,rfl⟩ := eq
      have bound := length.2
      simpa only [rest,paths] using bound
    obtain ⟨enough,remaining⟩ := reserve (n := n) has len
    apply timedDirectStep selected idx inv found fn decl ordinary params slice finite block checked
      generated valid uniform enough fresh rs
    intro data read
    obtain ⟨pre,delivered⟩ := Wrapper.rangeCall left fn ordinary params read
    refine ⟨pre,?_⟩
    intro v t u live post sent typed k time
    apply restart
    · rw [after]
      exact ready
    · exact stack
    · rw [after]
      exact delivered v t u live post sent typed
    · rw [after]
      exact remaining k time
  · exact timedChildStep selected inv child fresh rs

#print axioms timedChecks
end Makoto.S1.HostLive.StaticFlow.Sequence
