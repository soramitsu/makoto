import HostNestedWork

/-! Three levels of execution on the same machine. The middle level
    may issue host requests and call a finite ordinary helper. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {i j k N : Nat} {f g : Func} {b : Raw.Budget}
  {args : List Full.Value} {input : Calls.Oracle} {obs : Machine.Obs} {w : Effects.World}
  {code body : Block} {slots : List Nat}

theorem nestedChecks {limit : Bool}
    (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (agree : HostQuestions.Fixed.Agrees p obs) (ok : chain p (byNullary j) code = true)
    (initial : ∀ s, Calls.prepare p f args = some s → Wrapper.Pending p f args code s (fun _ => False))
    (fn : p.fns[j]? = some g) (ordinary : g.intrinsic = none) (params : g.params = [])
    (block : g.body = some body) (ready : Nested.plan p (byValue k) body = true)
    (start : Goal.Requires p g [] → Wrapper.Pending p g [] body (Goal.loaded g []) (fun _ => False))
    (helper : Nested.Helper p k N) :
    Checks slots p i f code args input obs w b limit (allowance (allowance N body) code)
      (promises args) := by
  let M := allowance N body
  let H := allowance M code
  let I := timed p (byNullary j) f i args b input M H
  refine ⟨Nested.layers p g j (byValue k) N H I,?_,?_,?_⟩
  · intro s prep
    left
    left
    apply restart
    · rw [machine.init]; exact ok
    · trivial
    · rw [machine.init]; exact initial s prep
    · simp [machine.init,room,H,allowance,ticks,pendingTicks]
  · rintro _ c m u _ ((here | child) | leaf)
    · exact hasTime here
    · exact child.time
    · exact leaf.time
  intro c m world inv state fresh rs
  rcases state with (⟨h,here,has⟩ | child) | leaf
  · rcases single selected idx agree inv here fresh rs with done | transfer
    · exact timedStep (fun _ _ _ proof => Or.inl (Or.inl proof)) has done
    obtain ⟨x,n,s,spine,dst,target,xs,site,span,tail,rfl,rfl,rest,allowed,test,stack,left⟩ := transfer
    obtain ⟨same,rfl⟩ := nullary allowed
    subst target
    obtain ⟨next,found,after⟩ := unroll rest
    rw [rest] at left
    have len : n + (paths max tail (pendingTicks max spine) + 1) ≤ h := by
      obtain ⟨y,l,_,stack',eq,_,length,_⟩ := here
      simp only [pos,Raw.Config.mk.injEq,Raw.Frame.mk.injEq,List.cons.injEq,Raw.Cont.block.injEq] at eq
      obtain ⟨⟨_,⟨rfl,rfl⟩,_⟩,_,rfl⟩ := eq
      simpa only [rest,paths] using length.2
    obtain ⟨enough,remaining⟩ := reserve (n := n) has len
    obtain ⟨pre,delivered⟩ := Wrapper.nullaryCall left fn ordinary params
    obtain ⟨_,active⟩ := inv
    apply nullaryStep (spine := spine) active.synced fn ordinary params block rfl found fresh rs
    intro space
    let m := Calls.boot f i s b input
    let t : Nested.Suspended :=
      ⟨⟨i,.block next :: spine,false,false⟩,[],m.live,[],dst,input,m.room-1,n+1+M⟩
    refine .inl (.inr ⟨t,enough,?_,machine.start body,n+1,[],Goal.loaded g [],n+1+ticks max body,
      rfl,rfl,?_,?_⟩)
    · intro v r u live post given shaped world' l time
      have restored : m.room-1+1 = m.room := Nat.sub_add_cancel space
      change Calls.shape p ⟨{m.live with store := u},input,[],m.room-1+1⟩ = true at shaped
      change I (pos i next l spine) ⟨{m.live with store := u},input,[],m.room-1+1⟩ world'
      rw [restored] at shaped ⊢
      have typed := Goal.actTyped (S := Calls.boot f i u b input) shaped idx
      apply restart
      · rw [after]; exact test
      · exact stack
      · rw [after]; exact delivered v r u live post given typed
      · rw [after]; exact remaining l time
    · simp only [room,t,Nat.add_sub_cancel_left,M,allowance]
      omega
    · rw [machine.init]
      exact ⟨⟨Nat.zero_le _,Nat.le_refl _⟩,ready,trivial,start pre⟩
  · exact Nested.work selected fn params agree helper inv child fresh rs
  · exact timedChildStep selected inv leaf fresh rs

#print axioms nestedChecks
end Makoto.S1.HostLive.StaticFlow.Sequence
