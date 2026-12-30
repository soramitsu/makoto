import HostTypedBridgeArgs
import HostTimeAllowance

/-! Choose the callee at the reached site. Every allowed call carries
    a bound no larger than the common allowance, for the actual
    arguments on any branch. The caller may target different leaves
    at each site and need not take the most expensive path. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Branches
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable [Meaning] {p : Schema.Program} {f : Func} {i j n dst H N site : Nat}
    {slots : List Nat} {b : Raw.Budget} {input : Calls.Oracle} {obs : Machine.Obs}
    {allow : Policy} {args : List Full.Value} {code : Block} {x next : Window}
    {spine : Raw.Spine Window} {s : Store} {w : Effects.World} {sp : Schema.Span}
    {xs : List Arg} {Q : Machine.Goal Window} {I : Continue Window}

def Eligible (p : Schema.Program) (j : Nat) (xs : List Arg) (N : Nat) :=
  ∃ g os body rows m, p.fns[j]? = some g ∧ Calls.declared p g = true ∧
    g.intrinsic = none ∧ (∀ q ∈ g.params, q.mode = .Value) ∧
    Calls.operandsOf xs = some os ∧ g.params.length = os.length ∧
    g.mayDiverge = false ∧ g.body = some body ∧
    Static.block p g body (Static.begin g) = some ⟨none,[]⟩ ∧
    Goal.goals p g = some rows ∧ (∀ o ∈ rows, o.Valid p) ∧ m ≤ N ∧
    ∀ vs, Goal.Suits p g vs → Goal.Requires p g vs →
      Bound p g [.block (machine.start body)] (Goal.loaded g vs) m

theorem transit (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (inv : Inv slots.contains ⟨f,args⟩ p b (pos i x n spine) (Calls.boot f i s b input))
    (found : machine.fetch x = some (⟨.Call (some dst) (.Fn j) xs [],site,sp⟩,next))
    (eligible : Eligible p j xs N)
    (left : Wrapper.Pending p f args
      (⟨.Call (some dst) (.Fn j) xs [],site,sp⟩::code) s (Resumes p f args spine))
    (enough : n+1+N ≤ H) (fresh : spent machine b (pos i x n spine) = false)
    (rs : Machine.Tape obs)
    (resume : ∀ u k, k ≤ n+1+N → Wrapper.Pending p f args code u (Resumes p f args spine) →
      I (pos i next k spine) (Calls.boot f i u b input) w) :
    localGoal p b Q (timedExtend p I H) (pos i x n spine)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
        (pos i x n spine).live.stack) := by
  obtain ⟨g,os,body,rows,m,fn,decl,plain,params,ops,len,finite,block,typed,gen,goals,small,time⟩ :=
    eligible
  apply timedValuesStep selected idx inv found fn decl plain params ops len finite block typed
    gen goals time (by omega) fresh rs
  intro data t read
  obtain ⟨pre,after⟩ := delivery left fn plain params ops len read
  exact ⟨pre,fun v store u live post sent good k used =>
    resume u k (by omega) (after v store u live post sent good)⟩

theorem checks {limit : Bool}
    (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (agree : HostQuestions.Fixed.Agrees p obs) (path : chain p allow code = true)
    (initial : ∀ s, Calls.prepare p f args = some s → Wrapper.Pending p f args code s (fun _ => False))
    (edges : ∀ j xs, allow j xs = true → Eligible p j xs N) :
    Checks slots p i f code args input obs w b limit (allowance N code) (promises args) := by
  let H := allowance N code
  let active := timed p allow f i args b input N H
  refine ⟨timedExtend p active H,?_,?_,?_⟩
  · intro s prep
    left
    apply restart
    · rw [machine.init]; exact path
    · trivial
    · rw [machine.init]; exact initial s prep
    simp [machine.init,room,H,allowance,ticks,pendingTicks]
  · rintro _ c m u _ (here | child)
    · exact hasTime here
    exact child.time
  intro c m world inv state fresh rs
  rcases state with ⟨h,here,has⟩ | child
  · rcases single selected idx agree inv here fresh rs with done | transfer
    · exact timedStep (fun _ _ _ proof => Or.inl proof) has done
    obtain ⟨x,n,s,spine,dst,target,xs,site,span,tail,rfl,rfl,rest,allowed,ready,stack,left⟩ := transfer
    obtain ⟨next,found,after⟩ := unroll rest
    rw [rest] at left
    have len : n + (paths max tail (pendingTicks max spine) + 1) ≤ h := by
      obtain ⟨_,_,_,_,eq,_,length,_⟩ := here
      simp only [pos,Raw.Config.mk.injEq,Raw.Frame.mk.injEq,List.cons.injEq,Raw.Cont.block.injEq] at eq
      obtain ⟨⟨_,⟨rfl,rfl⟩,_⟩,_,rfl⟩ := eq
      simpa only [rest,paths] using length.2
    obtain ⟨enough,remaining⟩ := reserve (n := n) has len
    apply transit selected idx inv found (edges target xs allowed) left enough fresh rs
    intro u k time delivered
    apply restart
    · rw [after]; exact ready
    · exact stack
    · rw [after]; exact delivered
    rw [after]; exact remaining k time
  exact timedChildStep selected inv child fresh rs

#print axioms transit
#print axioms checks
end Makoto.S1.HostLive.StaticFlow.Sequence.Branches
