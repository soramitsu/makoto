import HostNestedDispatch
import HostLentChecks

/-! A nested call may lend one mutable root and three shared inputs.
    On return the same suspended caller, including its outer stack and
    deadline, resumes with the delivered contents and updated world. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Nested
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {f g entry : Func} {head : Wrapper.Head}
  {i target H : Nat} {b : Raw.Budget} {Q : Machine.Goal Window}
  {slots : List Nat} {root : Origin} {obs : Machine.Obs} {I : Continue Window}

theorem loanEdge (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (fn : p.fns[target]? = some g) (ordinary : g.intrinsic = none)
    (params : g.params = [⟨0,.Ref⟩,⟨1,.Ref⟩,⟨2,.Ref⟩,⟨3,.RefMut⟩])
    (slices : ∀ l, l < 4 → ∃ d, g.locals[l]? = some d ∧ d.ty = .Slice (.Int .U8))
    (body : g.body = some head.body) :
    Edge p b f entry i (byMutable target) slots root obs 2 H I
      (Lent.live p target g head (inside p f i (byMutable target) 2 H I) H) Q := by
  intro t x n spine s h dst k xs site span code w inv rest extra deadline returnTo allowed
    length tail stacked left fresh rs
  obtain ⟨same,a,j,y,d,rfl⟩ := mutableEdge extra
  subst k
  obtain ⟨next,found,after⟩ := unroll rest
  rw [rest] at length left
  have before : n + (paths max code (pendingTicks max spine) + 1) ≤ h := by
    simpa only [paths] using length.2
  obtain ⟨enough,remaining⟩ := reserve allowed before
  obtain ⟨caller,current⟩ := inv
  have good : accepts p g slots.contains = true := by
    apply closedCalls selected target _ g fn
    obtain ⟨st,_,checked⟩ := current.checked
    change Flows p caller slots.contains (machine.rest x) st (dest p caller slots.contains spine) at checked
    rw [rest] at checked
    obtain ⟨_,one,_⟩ := splitBlock checked
    by_cases hit : target ∈ slots
    · exact List.contains_iff_mem.mpr hit
    simp [stmt,action,Machine.marked,fn,ordinary,console,Calls.printSite,Calls.output,body,hit,guard,Alternative.failure] at one
  have depth : 0 < b.depth := current.synced.2.1 ▸ Nat.zero_lt_succ _
  apply mutableEnter (spine := spine) selected ⟨caller,current⟩ fn ordinary body rfl found fresh rs
  intro vs looks back store space given typed
  have live := mutableAdmissible params slices given typed
  obtain ⟨pre,delivered⟩ := Wrapper.standardCall left fn ordinary rfl given
  obtain ⟨_,targeted⟩ := mutableLoans params given
  have keys : (back.map (·.1)).Nodup := by rw [targeted]; simp
  obtain ⟨initial,_,_,prep,_⟩ := StaticFlow.entry good fn live depth t.input
  have exactStore : initial = Goal.loaded g vs := (Calls.prepared prep).1
  subst initial
  let l : Lent.Loan := ⟨⟨i,.block next :: spine,false,false⟩,t.caller::t.saved,
    (t.data i store).live,t.up::t.outer,dst,t.input,t.depth-1,looks.map (·.1),back,vs,n+1⟩
  refine .inr ⟨l,Nat.le_trans enough deadline,keys,?_,.inl ⟨rfl,_,rfl,prep,live,pre⟩⟩
  intro v r u value complete spans post sent shaped world
  have restored : t.depth-1+1 = t.depth := Nat.sub_add_cancel space
  change Calls.shape p (active (t.up::t.outer) (some t.dst) (t.depth-1+1) t.input i u) = true at shaped
  change inside p f i (byMutable target) 2 H I (t.atPC i next (n+1+2) spine)
    (active (t.up::t.outer) (some t.dst) (t.depth-1+1) t.input i u) world
  rw [restored] at shaped ⊢
  have callerTyped := Goal.actTyped (S := t.data i u) shaped idx
  apply resume (x := next) (s := u) deadline returnTo (remaining _ (Nat.le_refl _)) _ _ stacked
  · rw [after]; exact delivered v r u value complete spans post sent callerTyped
  · rw [after]; exact ⟨Nat.zero_le _,Nat.le_refl _⟩
  · rw [after]; exact tail

#print axioms loanEdge
end Makoto.S1.HostLive.StaticFlow.Sequence.Nested
