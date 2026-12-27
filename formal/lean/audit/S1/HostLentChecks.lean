import HostLentAction
import HostTimeAllowance

/-! A caller may interleave local statements, branches, host operations
    and ordinary calls to a host wrapper. Each completed call consumes
    two child ticks. Its updated world and delivered loans flow into the
    remaining caller instructions. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {i j : Nat} {f g : Func} {b : Raw.Budget}
  {args : List Full.Value} {input : Calls.Oracle} {obs : Machine.Obs} {w : Effects.World}
  {code : Block} {h : Wrapper.Head} {rows : List Obligation}

theorem mutableChecks {limit : Bool}
    (selected : selection p [i,j] = true) (idx : p.fns[i]? = some f)
    (agree : HostQuestions.Fixed.Agrees p obs) (ok : chain p (byMutable j) code = true)
    (initial : ∀ s, Calls.prepare p f args = some s → Wrapper.Pending p f args code s (fun _ => False))
    (fn : p.fns[j]? = some g) (ordinary : g.intrinsic = none)
    (params : g.params = [⟨0,.Ref⟩,⟨1,.Ref⟩,⟨2,.Ref⟩,⟨3,.RefMut⟩])
    (slices : ∀ l, l < 4 → ∃ d, g.locals[l]? = some d ∧ d.ty = .Slice (.Int .U8))
    (body : g.body = some h.body) (tag : Machine.marked p h.kind = true)
    (away : 4 ≤ h.dst)
    (made : HostQuestions.walk p g none = some rows) (valid : Wrapper.AllGoals p rows) :
    Checks [i,j] p i f code args input obs w b limit (allowance 2 code) (promises args) := by
  let H := allowance 2 code
  let I := timed p (byMutable j) f i args b input 2 H
  refine ⟨Lent.live p j g h I H,?_,?_,?_⟩
  · intro s prep
    left
    apply restart
    · rw [machine.init]; exact ok
    · trivial
    · rw [machine.init]; exact initial s prep
    · simp [machine.init,room,H,allowance,ticks,pendingTicks]
  · rintro _ c m u _ (here | loan)
    · exact hasTime here
    · exact loan.early
  intro c m world inv state fresh rs
  rcases state with ⟨z,here,has⟩ | loan
  · rcases single selected idx agree inv here fresh rs with done | transfer
    · exact timedStep (fun _ _ _ proof => Or.inl proof) has done
    obtain ⟨x,n,s,spine,dst,target,xs,site,span,tail,rfl,rfl,rest,allowed,test,stack,left⟩ := transfer
    obtain ⟨same,a,k,y,d,rfl⟩ := mutableEdge allowed
    subst target
    obtain ⟨next,found,after⟩ := unroll rest
    rw [rest] at left
    have len : n + (paths max tail (pendingTicks max spine) + 1) ≤ z := by
      obtain ⟨r,l,_,stack',eq,_,length,_⟩ := here
      simp only [pos,Raw.Config.mk.injEq,Raw.Frame.mk.injEq,List.cons.injEq,Raw.Cont.block.injEq] at eq
      obtain ⟨⟨_,⟨rfl,rfl⟩,_⟩,_,rfl⟩ := eq
      simpa only [rest,paths] using length.2
    obtain ⟨enough,remaining⟩ := reserve (n := n) has len
    apply mutableEnter (spine := spine) selected inv fn ordinary body rfl found fresh rs
    intro vs looks back t space given typed
    have live := mutableAdmissible params slices given typed
    obtain ⟨pre,delivered⟩ := Wrapper.standardCall left fn ordinary rfl given
    obtain ⟨_,target⟩ := mutableLoans params given
    have keys : (back.map (·.1)).Nodup := by rw [target]; simp
    obtain ⟨g',index,good⟩ := member (i := j) selected (by simp)
    rw [fn] at index
    cases index
    have depth : 0 < b.depth := by change 0 < b.depth-1 at space; omega
    obtain ⟨s',_,_,prep,_⟩ := entry good fn live depth input
    have exactStore : s' = Goal.loaded g vs := (Calls.prepared prep).1
    subst s'
    let m := Calls.boot f i s b input
    let l : Lent.Loan := ⟨⟨i,.block next :: spine,false,false⟩,[],{m.live with store := t},[],
      dst,input,m.room-1,looks.map (·.1),back,vs,n+1⟩
    refine .inr ⟨l,enough,keys,?_,.inl ⟨rfl,_,rfl,prep,live,pre⟩⟩
    intro v r u value complete spans post sent shaped world'
    have restored : m.room-1+1 = m.room := Nat.sub_add_cancel space
    change Calls.shape p ⟨{m.live with store := u},input,[],m.room-1+1⟩ = true at shaped
    change I (pos i next (n+1+2) spine) ⟨{m.live with store := u},input,[],m.room-1+1⟩ world'
    rw [restored] at shaped ⊢
    have caller := Goal.actTyped (S := Calls.boot f i u b input) shaped idx
    apply restart
    · rw [after]; exact test
    · exact stack
    · rw [after]; exact delivered v r u value complete spans post sent caller
    · rw [after]; exact remaining _ (Nat.le_refl _)
  · exact Lent.step selected fn body tag (by rw [params]; exact away) made valid agree inv loan fresh rs

#print axioms mutableChecks
end Makoto.S1.HostLive.StaticFlow.Sequence
