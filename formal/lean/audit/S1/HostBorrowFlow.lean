import HostLoanJoin
import HostBorrow
import HostDirectStep

/-! One ordinary callee can be entered repeatedly at shared range sites.
    Return to the actual saved caller with no parser time estimate. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def promises [Meaning] (args : List Full.Value) : Contract :=
  fun p f _ m _ v => Goal.Promises p f args m.live.store v

def active [Meaning] (p : Schema.Program) (j : Nat) (f : Func) (i : Nat)
    (args : List Full.Value) (b : Raw.Budget) (input : Calls.Oracle) : Continue Window :=
  fun c m w => ∃ low high, phase p (borrow j) f i args b input low high c m w

variable [Meaning] {p : Schema.Program} {i j : Nat} {f g : Func} {b : Raw.Budget}
  {args : List Full.Value} {input : Calls.Oracle} {obs : Machine.Obs} {w : Effects.World}
  {code body : Block} {rows : List Obligation}

theorem weaken {low high : Nat} {c : Raw.Config Window} {run : X (Machine.Change obs)}
    (proof : localGoal p b (source args low high p f)
      (phase p (borrow j) f i args b input low high) c run) :
    localGoal p b (promises args p f) (extend p (active p j f i args b input)) c run := by
  cases run with
  | error => exact proof
  | ok d =>
    simp only [localGoal] at proof ⊢
    cases h : d.result <;> rw [h] at proof
    · exact Or.inl ⟨low,high,proof⟩
    · exact proof.2.2

theorem borrowChecks
    (selected : selection p [i,j] = true) (idx : p.fns[i]? = some f)
    (agree : HostQuestions.Fixed.Agrees p obs)
    (ok : chain p (borrow j) code = true)
    (initial : ∀ s, Calls.prepare p f args = some s → Wrapper.Pending p f args code s (fun _ => False))
    (fn : p.fns[j]? = some g) (decl : Calls.declared p g = true)
    (ordinary : g.intrinsic = none) (params : g.params = [⟨0,.Ref⟩])
    (slice : Calls.elems p g 0 = true) (finite : g.mayDiverge = false)
    (block : g.body = some body) (checked : Static.block p g body (Static.begin g) = some ⟨none,[]⟩)
    (generated : Goal.goals p g = some rows) (valid : ∀ o ∈ rows, o.Valid p) :
    Checks [i,j] p i f code args input obs w b true 0 (promises args) := by
  refine ⟨extend p (active p j f i args b input),?_,by simp,?_⟩
  · intro s prep
    left
    refine ⟨ticks min code,ticks max code,machine.start code,0,s,[],rfl,rfl,?_⟩
    rw [machine.init]
    exact ⟨by simp [Timing,ticks,pendingTicks],ok,by trivial,initial s prep⟩
  intro c m world inv state fresh rs
  rcases state with ⟨low,high,here⟩ | child
  · rcases single selected idx agree inv here fresh rs with done | call
    · exact weaken done
    obtain ⟨x,n,s,spine,dst,target,xs,site,span,tail,rfl,rfl,rest,allow,ready,stack,left⟩ := call
    obtain ⟨rfl,l,lo,hi,rfl⟩ := borrowed allow
    obtain ⟨next,found,after⟩ := unroll rest
    rw [rest] at left
    apply directStep selected idx inv found fn decl ordinary params slice finite block checked
      generated valid fresh rs
    intro data read
    obtain ⟨pre,delivered⟩ := Wrapper.rangeCall left fn ordinary params read
    refine ⟨pre,?_⟩
    intro v t u live post sent typed k
    refine ⟨0,k + paths max tail (pendingTicks max spine),next,k,u,spine,rfl,rfl,?_⟩
    rw [after]
    exact ⟨⟨Nat.zero_le _,Nat.le_refl _⟩,ready,stack,delivered v t u live post sent typed⟩
  · exact childStep selected inv child fresh rs

#print axioms borrowChecks
end Makoto.S1.HostLive.StaticFlow.Sequence
