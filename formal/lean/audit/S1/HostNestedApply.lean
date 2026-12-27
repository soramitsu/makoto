import HostNestedBody

/-! Composition of ordinary host callees. Each call uses the current
    transfer state. The supplied proof for a child runs until control
    passes back to its own suspended caller. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Nested
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {slots : List Nat} {i j N H : Nat}
  {f g entry : Func} {b : Raw.Budget} {root : Origin} {obs : Machine.Obs}
  {input : Calls.Oracle} {w : Effects.World} {code body : Block}
  {I J : Continue Window} {Q : Machine.Goal Window} {allow : Policy}

theorem ordinary (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (params : f.params = []) (agree : HostQuestions.Fixed.Agrees p obs)
    (ready : plan p (byNullary j) code = true)
    (start : Goal.Requires p f [] → Wrapper.Pending p f [] code (Goal.loaded f []) (fun _ => False))
    (fn : p.fns[j]? = some g) (plain : g.intrinsic = none)
    (empty : g.params = []) (block : g.body = some body)
    (child : Callee p slots j g body b obs N) :
    Callee p slots i f code b obs (allowance N code) := by
  apply build selected idx params agree ready start
  intro root entry H Q I
  obtain ⟨J,ext,begin⟩ := child root entry H Q (inside p f i (byNullary j) N H I)
  refine ⟨J,ext,?_⟩
  intro t x n spine s h dst k xs site span tail w inv rest extra deadline returnTo allowed
    length test stacked left fresh rs
  obtain ⟨same,rfl⟩ := nullary extra
  subst k
  obtain ⟨next,found,after⟩ := unroll rest
  rw [rest] at length left
  have before : n + (paths max tail (pendingTicks max spine) + 1) ≤ h := by
    simpa only [paths] using length.2
  obtain ⟨enough,restart⟩ := reserve allowed before
  apply invoke (spine := spine) idx fn plain empty block begin inv rfl found left
    (Nat.le_trans enough deadline) fresh rs
  intro u a world time delivered
  refine .inr ⟨t,deadline,returnTo,next,a,spine,u,_,rfl,rfl,restart a time,?_⟩
  rw [after]
  exact ⟨⟨Nat.zero_le _,Nat.le_refl _⟩,test,stacked,delivered⟩

theorem rootChecks {limit : Bool} {args : List Full.Value}
    (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (agree : HostQuestions.Fixed.Agrees p obs) (ok : chain p (byNullary j) code = true)
    (initial : ∀ s, Calls.prepare p f args = some s → Wrapper.Pending p f args code s (fun _ => False))
    (fn : p.fns[j]? = some g) (plain : g.intrinsic = none)
    (empty : g.params = []) (block : g.body = some body)
    (child : Callee p slots j g body b obs N) :
    Checks slots p i f code args input obs w b limit (allowance N code) (promises args) := by
  let H := allowance N code
  let I := timed p (byNullary j) f i args b input N H
  obtain ⟨J,ext,begin⟩ := child ⟨f,args⟩ f H (promises args p f) I
  refine ⟨J,?_,?_,?_⟩
  · intro s prep
    apply ext.lift
    apply restart
    · rw [machine.init]; exact ok
    · trivial
    · rw [machine.init]; exact initial s prep
    · simp [machine.init,room,H,allowance,ticks,pendingTicks]
  · intro _ c m u _ here
    exact (ext.time _ _ _ here).elim hasTime id
  intro c m world inv state fresh rs
  rcases ext.step _ _ _ inv state fresh rs with ⟨h,here,has⟩ | done
  · rcases Sequence.single selected idx agree inv here fresh rs with finished | transfer
    · exact timedStep ext.lift has finished
    obtain ⟨x,n,s,spine,dst,target,xs,site,span,tail,rfl,rfl,rest,allowed,test,stacked,left⟩ := transfer
    obtain ⟨same,rfl⟩ := nullary allowed
    subst target
    obtain ⟨next,found,after⟩ := unroll rest
    rw [rest] at left
    have len : n + (paths max tail (pendingTicks max spine) + 1) ≤ h := by
      obtain ⟨y,k,_,stack',eq,_,length,_⟩ := here
      simp only [Sequence.pos,Raw.Config.mk.injEq,Raw.Frame.mk.injEq,List.cons.injEq,
        Raw.Cont.block.injEq] at eq
      obtain ⟨⟨_,⟨rfl,rfl⟩,_⟩,_,rfl⟩ := eq
      simpa only [rest,paths] using length.2
    obtain ⟨enough,remaining⟩ := reserve (n := n) has len
    apply invoke (spine := spine) idx fn plain empty block begin inv rfl found left enough fresh rs
    intro u k world' time delivered
    apply restart (x := next) (spine := spine) (s := u)
    · rw [after]; exact test
    · exact stacked
    · rw [after]; exact delivered
    · rw [after]; exact remaining _ time
  · exact done

#print axioms ordinary
#print axioms rootChecks
end Makoto.S1.HostLive.StaticFlow.Sequence.Nested
