import HostSharedInvoke

/-! Two continuations can share a single entry. Each path gets the
    same deadline, even though the shorter one may finish early. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Shared
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {slots : List Nat} {i H N : Nat}
  {g f h entry : Func} {b : Raw.Budget} {root : Origin} {obs : Machine.Obs}
  {input : Calls.Oracle} {w : Effects.World} {code a z : Block} {left right : List Obligation}
  {I J K : Continue Window} {Q : Machine.Goal Window}

def either (J K : Continue Window) : Continue Window :=
  fun c m w => J c m w ∨ K c m w

omit [Meaning] in
theorem combine (one : Nested.Extension p slots root entry b obs H Q I J)
    (two : Nested.Extension p slots root entry b obs H Q I K) :
    Nested.Extension p slots root entry b obs H Q I (either J K) := by
  refine ⟨fun c m w r => .inl (one.lift c m w r),?_,?_⟩
  · rintro c m w (a | b)
    · exact one.time c m w a
    · exact two.time c m w b
  · rintro c m w inv (a | b) fresh rs
    · exact (one.step c m w inv a fresh rs).imp_right
        (Nested.widen (fun _ _ _ proof => Or.inl proof))
    · exact (two.step c m w inv b fresh rs).imp_right
        (Nested.widen (fun _ _ _ proof => Or.inr proof))

theorem rootChecks {limit : Bool}
    (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (agree : HostQuestions.Fixed.Agrees p obs) (ok : chain p (byTls 7 8) code = true)
    (initial : ∀ s, Calls.prepare p f [] = some s → Wrapper.Pending p f [] code s (fun _ => False))
    (seven : UpgradeRows.Caller p g a left) (eight : ServeRows.Caller p h z right)
    (costA : allowance 17 a ≤ N) (costB : allowance 17 z ≤ N)
    (children : ∀ (bound : Nat) I, ∃ J K,
      Nested.Extension p slots ⟨f,[]⟩ f b obs bound (promises [] p f) I J ∧
      Nested.Extension p slots ⟨f,[]⟩ f b obs bound (promises [] p f) I K ∧
      Start p 7 g a [2] (allowance 17 a) bound I J ∧ Start p 8 h z [] (allowance 17 z) bound I K) :
    Checks slots p i f code [] input obs w b limit (allowance N code) (promises []) := by
  let H := allowance N code
  let I := timed p (byTls 7 8) f i [] b input N H
  obtain ⟨U,V,one,two,first,second⟩ := children H I
  have ext := combine one two
  refine ⟨either U V,?_,?_,?_⟩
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
  rcases ext.step _ _ _ inv state fresh rs with ⟨high,here,has⟩ | done
  · rcases Sequence.single selected idx agree inv here fresh rs with finished | transfer
    · exact timedStep ext.lift has finished
    obtain ⟨x,n,s,spine,dst,target,xs,site,span,tail,rfl,rfl,rest,allowed,test,stacked,leftover⟩ := transfer
    obtain ⟨next,found,after⟩ := unroll rest
    rw [rest] at leftover
    have len : n + (paths max tail (pendingTicks max spine) + 1) ≤ high := by
      obtain ⟨y,k,_,stack',eq,_,length,_⟩ := here
      simp only [Sequence.pos,Raw.Config.mk.injEq,Raw.Frame.mk.injEq,List.cons.injEq,
        Raw.Cont.block.injEq] at eq
      obtain ⟨⟨_,⟨rfl,rfl⟩,_⟩,_,rfl⟩ := eq
      simpa only [rest,paths] using length.2
    obtain ⟨enough,remaining⟩ := reserve (n := n) has len
    have again : ∀ u k world', k ≤ n+1+N → Wrapper.Pending p f [] tail u (Resumes p f [] spine) →
        I (Sequence.pos i next k spine) (Calls.boot f i u b input) world' := by
      intro u k world' time delivered
      apply restart
      · rw [after]; exact test
      · exact stacked
      · rw [after]; exact delivered
      · rw [after]; exact remaining _ time
    rcases tlsEdge allowed with ⟨rfl,fd,mode,l,lo,hi,rfl⟩ | ⟨rfl,mode,rfl⟩
    · apply Nested.widen (I := U) (fun _ _ _ proof => Or.inl proof)
      apply invoke (spine := spine) selected idx seven.fn seven.ordinary seven.body first inv rfl
        found (upgrade seven leftover) (Nat.le_trans (Nat.add_le_add_left costA _) enough) fresh rs
      exact fun u k v time => again u k v (Nat.le_trans time (Nat.add_le_add_left costA _))
    · apply Nested.widen (I := V) (fun _ _ _ proof => Or.inr proof)
      apply invoke (spine := spine) selected idx eight.fn eight.ordinary eight.body second inv rfl
        found (serve eight leftover) (Nat.le_trans (Nat.add_le_add_left costB _) enough) fresh rs
      exact fun u k v time => again u k v (Nat.le_trans time (Nat.add_le_add_left costB _))
  · exact done

#print axioms combine
#print axioms rootChecks
end Makoto.S1.HostLive.StaticFlow.Sequence.Shared
