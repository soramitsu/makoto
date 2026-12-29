import HostSharedDispatch
import HostNestedBody

/-! Suspend one caller while a shared-view function and its own
    credential reader run. The inner and outer deadlines differ. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Shared
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {slots : List Nat} {i H : Nat}
  {f g entry : Func} {b : Raw.Budget} {root : Origin} {obs : Machine.Obs}
  {code body : Block} {rows : List Obligation} {I : Continue Window} {Q : Machine.Goal Window}

def Start (p : Schema.Program) (i : Nat) (f : Func) (code : Block) (views : List Nat)
    (N H : Nat) (I J : Continue Window) :=
  ∀ (t : Suspended) n, n + N ≤ t.deadline → t.deadline ≤ H → Returns p f t I →
    t.views = views → Static.Admissible p f t.args → Goal.Requires p f t.args →
    ∀ w, J (t.atPC i (machine.start code) n []) (t.data i (Goal.loaded f t.args)) w

theorem edge (selected : selection p slots = true) (six : 6 ∈ slots)
    (idx : p.fns[i]? = some f) (reader : TlsRows.Caller p g body rows)
    (decl : Credential.declared g = true) (test : Reader.accepts p body = true)
    (depth : 0 < b.depth) :
    Edge p b f entry i (byCredential 6) slots root obs 17 H I
      (Reader.live p g (inside p f i (byCredential 6) 17 H I) H) Q := by
  intro t x n spine s h dst k xs site span tail w inv rest extra deadline returnTo allowed
    length pending stacked left fresh rs
  obtain ⟨next,found,after⟩ := unroll rest
  rw [rest] at length left
  have before : n + (paths max tail (pendingTicks max spine) + 1) ≤ h := by
    simpa only [paths] using length.2
  obtain ⟨enough,restart⟩ := reserve allowed before
  apply Reader.enter (spine := spine) selected six idx reader decl test depth inv rfl rfl found
    extra left (Nat.le_trans enough deadline) fresh rs
  intro u a world time delivered
  refine .inr ⟨t,deadline,returnTo,next,a,spine,u,_,rfl,rfl,restart a time,?_⟩
  rw [after]
  exact ⟨⟨Nat.zero_le _,Nat.le_refl _⟩,pending,stacked,delivered⟩

theorem build {views : List Nat}
    (selected : selection p slots = true) (six : 6 ∈ slots) (mem : i ∈ slots)
    (idx : p.fns[i]? = some f) (plain : ∀ q ∈ f.params, q.mode ≠ .RefMut)
    (agree : HostQuestions.Fixed.Agrees p obs)
    (ready : plan p (byCredential 6) views code = true)
    (initial : ∀ {args : List Full.Value} {s : Store}, Static.Admissible p f args →
      Goal.Requires p f args → Calls.prepare p f args = some s →
      Wrapper.Pending p f args code s (fun _ => False))
    (bundle : TlsRows.Bundle p) (reader : TlsRows.Caller p g body rows)
    (decl : Credential.declared g = true) (test : Reader.accepts p body = true)
    (depth : 0 < b.depth) :
    ∃ J, Nested.Extension p slots root entry b obs H Q I J ∧
      Start p i f code views (allowance 17 code) H I J := by
  let K := inside p f i (byCredential 6) 17 H I
  refine ⟨Reader.live p g K H,⟨fun _ _ _ h => .inl (.inl (.inl h)),?_,?_⟩,?_⟩
  · rintro c m w (((base | here) | loan) | leaf)
    · exact .inl base
    · exact .inr here.time
    · exact .inr loan.early
    · exact .inr leaf.time
  · rintro c m w inv (((base | here) | loan) | leaf) fresh rs
    · exact .inl base
    · exact .inr (dispatch selected idx plain agree inv here fresh rs
        (fun _ _ _ h => .inl (.inl h)) (edge selected six idx reader decl test depth))
    · exact .inr (Reader.step selected reader.fn reader.params bundle agree inv loan fresh rs)
    · exact .inr (timedChildStep selected inv leaf fresh rs)
  intro t n due deadline cont shared good pre w
  obtain ⟨_,fn,accepted⟩ := member selected mem
  rw [idx] at fn
  cases fn
  obtain ⟨s,_,_,prep,_⟩ := StaticFlow.entry accepted idx good depth t.input
  have eq : s = Goal.loaded f t.args := (Calls.prepared prep).1
  subst s
  refine .inl (.inl (.inr ⟨t,deadline,cont,machine.start code,n,[],Goal.loaded f t.args,
    n+ticks max code,rfl,rfl,?_,?_⟩))
  · unfold allowance at due
    simp only [room,Nat.add_sub_cancel_left]
    omega
  · rw [machine.init,shared]
    exact ⟨⟨Nat.zero_le _,Nat.le_refl _⟩,ready,trivial,initial good pre prep⟩

#print axioms edge
#print axioms build
end Makoto.S1.HostLive.StaticFlow.Sequence.Shared
