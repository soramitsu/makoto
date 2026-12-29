import HostTimeAllowance
import HostTimedChild

/-! Carry the caller's deadline through an ordinary call. The budget
    reserves enough for the callee and every saved continuation. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {i j N : Nat} {f g : Func} {b : Raw.Budget}
  {args : List Full.Value} {input : Calls.Oracle} {obs : Machine.Obs} {w : Effects.World}
  {code body : Block} {rows : List Obligation}

/-- The obligation for the callee is local to its call site. The proof
    returns the caller continuation with the same saved blocks. -/
def Edge (p : Schema.Program) (i j : Nat) (f : Func) (args : List Full.Value)
    (b : Raw.Budget) (input : Calls.Oracle) (obs : Machine.Obs) (allow : Policy) (N H : Nat) :=
  let I := timed p allow f i args b input N H
  ∀ x next n spine s dst target xs site sp tail world,
    Inv [i,j].contains ⟨f,args⟩ p b (pos i x n spine) (Calls.boot f i s b input) →
    machine.fetch x = some (⟨.Call (some dst) (.Fn target) xs [],site,sp⟩,next) →
    allow target xs = true →
    Wrapper.Pending p f args (⟨.Call (some dst) (.Fn target) xs [],site,sp⟩::tail) s
      (Resumes p f args spine) →
    n+1+N ≤ H → spent machine b (pos i x n spine) = false →
    ∀ rs : Machine.Tape obs,
      (∀ u k, k ≤ n+1+N → Wrapper.Pending p f args tail u (Resumes p f args spine) →
        I (pos i next k spine) (Calls.boot f i u b input) world) →
      localGoal p b (promises args p f) (timedExtend p I H) (pos i x n spine)
        (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,world,rs⟩
          (pos i x n spine).live.stack)

theorem withEdge {allow : Policy} {limit : Bool}
    (selected : selection p [i,j] = true) (idx : p.fns[i]? = some f)
    (agree : HostQuestions.Fixed.Agrees p obs) (ok : chain p allow code = true)
    (initial : ∀ s, Calls.prepare p f args = some s → Wrapper.Pending p f args code s (fun _ => False))
    (edge : Edge p i j f args b input obs allow N (allowance N code)) :
    Checks [i,j] p i f code args input obs w b limit (allowance N code) (promises args) := by
  let H := allowance N code
  let I := timed p allow f i args b input N H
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
    obtain ⟨x,n,s,spine,dst,target,xs,site,span,tail,rfl,rfl,rest,allowed,ready,stack,left⟩ := transfer
    obtain ⟨next,found,after⟩ := unroll rest
    rw [rest] at left
    have len : n + (paths max tail (pendingTicks max spine) + 1) ≤ h := by
      obtain ⟨y,k,_,stack',eq,_,length,_⟩ := here
      simp only [pos,Raw.Config.mk.injEq,Raw.Frame.mk.injEq,List.cons.injEq,Raw.Cont.block.injEq] at eq
      obtain ⟨⟨_,⟨rfl,rfl⟩,_⟩,_,rfl⟩ := eq
      have bound := length.2
      simpa only [rest,paths] using bound
    obtain ⟨enough,remaining⟩ := reserve (n := n) has len
    apply edge _ _ _ _ _ _ _ _ _ _ _ _ inv found allowed left enough fresh rs
    intro u k time delivered
    apply restart
    · rw [after]
      exact ready
    · exact stack
    · rw [after]
      exact delivered
    · rw [after]
      exact remaining k time
  · exact timedChildStep selected inv child fresh rs

#print axioms withEdge
end Makoto.S1.HostLive.StaticFlow.Sequence
