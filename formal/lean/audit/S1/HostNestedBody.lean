import HostNestedDispatch

/-! An ordinary callee with host effects can run on top of any caller
    stack. The proof retains a deadline for the return and leaves the
    continuation free to select another callee. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Nested
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {slots : List Nat} {i j N H : Nat}
  {f g entry : Func} {b : Raw.Budget} {root : Origin} {obs : Machine.Obs}
  {input : Calls.Oracle} {w : Effects.World} {code body : Block}
  {I J : Continue Window} {Q : Machine.Goal Window} {allow : Policy}

structure Extension (p : Schema.Program) (slots : List Nat) (root : Origin)
    (entry : Func) (b : Raw.Budget) (obs : Machine.Obs) (H : Nat) (Q : Machine.Goal Window)
    (I J : Continue Window) : Prop where
  lift : ∀ c m w, I c m w → J c m w
  time : ∀ c m w, J c m w → I c m w ∨ c.ticks < H
  step : ∀ c m w, Inv slots.contains root p b c m → J c m w → spent machine b c = false →
    ∀ rs : Machine.Tape obs, I c m w ∨ localGoal p b Q J c
      (effectAt machine (Machine.engine obs) p entry ⟨m,w,rs⟩ c.live.stack)

def Start (p : Schema.Program) (j : Nat) (g : Func) (body : Block) (N H : Nat)
    (I J : Continue Window) :=
  ∀ (t : Suspended) n, n + N ≤ t.deadline → t.deadline ≤ H → Returns p g t I →
    Goal.Requires p g [] → ∀ w, J (t.atPC j (machine.start body) n []) (t.data j (Goal.loaded g [])) w

def Callee (p : Schema.Program) (slots : List Nat) (j : Nat) (g : Func) (body : Block)
    (b : Raw.Budget) (obs : Machine.Obs) (N : Nat) :=
  ∀ root entry H Q I, ∃ J,
    Extension p slots root entry b obs H Q I J ∧ Start p j g body N H I J

theorem build (selected : selection p slots = true) (fn : p.fns[i]? = some f)
    (params : f.params = []) (agree : HostQuestions.Fixed.Agrees p obs)
    (ready : plan p allow code = true)
    (start : Goal.Requires p f [] → Wrapper.Pending p f [] code (Goal.loaded f []) (fun _ => False))
    (handle : ∀ root entry H Q I, ∃ J,
      Extension p slots root entry b obs H Q (inside p f i allow N H I) J ∧
      Edge p b f entry i allow slots root obs N H I J Q) :
    Callee p slots i f code b obs (allowance N code) := by
  intro root entry H Q I
  obtain ⟨J,ext,call⟩ := handle root entry H Q I
  refine ⟨J,⟨fun c m w h => ext.lift _ _ _ (.inl h),?_,?_⟩,?_⟩
  · intro c m w state
    rcases ext.time _ _ _ state with (base | here) | time
    · exact .inl base
    · exact .inr here.time
    · exact .inr time
  · intro c m w inv state fresh rs
    rcases ext.step _ _ _ inv state fresh rs with (base | here) | next
    · exact .inl base
    · exact .inr (dispatch selected fn params agree inv here fresh rs ext.lift call)
    · exact .inr next
  intro t n due deadline cont pre w
  apply ext.lift
  refine .inr ⟨t,deadline,cont,machine.start code,n,[],Goal.loaded f [],n+ticks max code,rfl,rfl,?_,?_⟩
  · unfold allowance at due
    simp only [room,Nat.add_sub_cancel_left]
    omega
  · rw [machine.init]
    exact ⟨⟨Nat.zero_le _,Nat.le_refl _⟩,ready,trivial,start pre⟩

theorem invoke {c : Raw.Config Window} {m : Calls.State} {x next : Window}
    {spine : Raw.Spine Window} {args : List Full.Value} {dst site : Nat} {span : Schema.Span}
    {R : Store → Prop}
    (idx : p.fns[m.live.fid]? = some f)
    (fn : p.fns[j]? = some g) (ordinary : g.intrinsic = none) (params : g.params = [])
    (block : g.body = some body)
    (openChild : Start p j g body N H I J)
    (inv : Inv slots.contains root p b c m)
    (top : c.live.stack = .block x :: spine)
    (found : machine.fetch x = some (⟨.Call (some dst) (.Fn j) [] [],site,span⟩,next))
    (left : Wrapper.Pending p f args (⟨.Call (some dst) (.Fn j) [] [],site,span⟩::code)
      m.live.store R)
    (enough : c.ticks+1+N ≤ H)
    (fresh : spent machine b c = false) (rs : Machine.Tape obs)
    (resume : ∀ u k world, k ≤ c.ticks+1+N → Wrapper.Pending p f args code u R →
      I ⟨{c.live with stack := .block next :: spine, waited := false},c.saved,k⟩
        {m with live := {m.live with store := u}} world) :
    localGoal p b Q J c
      (effectAt machine (Machine.engine obs) p entry ⟨m,w,rs⟩ c.live.stack) := by
  obtain ⟨pre,delivered⟩ := Wrapper.nullaryCall left fn ordinary params
  obtain ⟨_,act⟩ := inv
  apply nullaryStep act.synced fn ordinary params block top found fresh rs
  intro space
  let t : Suspended :=
    ⟨{c.live with stack := .block next :: spine, waited := false},c.saved,m.live,m.saved,
      dst,m.input,m.room-1,c.ticks+1+N⟩
  apply openChild t (c.ticks+1) (Nat.le_refl _) enough _ pre
  intro v r u value post given shaped world k time
  have restored : m.room-1+1 = m.room := Nat.sub_add_cancel space
  change Calls.shape p ⟨{m.live with store := u},m.input,m.saved,m.room-1+1⟩ = true at shaped
  change I _ ⟨{m.live with store := u},m.input,m.saved,m.room-1+1⟩ world
  rw [restored] at shaped ⊢
  have typed := Goal.actTyped (S := {m with live := {m.live with store := u}}) shaped idx
  exact resume u k world time (delivered v r u value post given typed)

#print axioms build
#print axioms invoke
end Makoto.S1.HostLive.StaticFlow.Sequence.Nested
