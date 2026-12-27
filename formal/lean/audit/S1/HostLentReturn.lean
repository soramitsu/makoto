import HostNestedLent
import HostLentState
import HostCredentialTyped

/-! Keep the capacity and type of the mutable argument through the
    intermediate locals and the size check. On return the checked copy
    supplies the original postcondition and the restored caller store. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Nested
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {entry g : Func} {b : Raw.Budget} {s t r u : Store}
  {args : List Full.Value} {d : Full.Change} {v v₁ v₂ : Full.Value}
  {i n site source : Nat} {x : Window} {sp : Schema.Span}
  {obs : Machine.Obs} {w : Effects.World} {I : Continue Window}
  {Q : Machine.Goal Window} {l : Lent.Loan} {root : Origin} {slots : List Nat}

private theorem unchanged (params : g.params = [⟨0,.Ref⟩,⟨1,.RefMut⟩])
    (lengths : Complete p g s ∧ Spans p g args s)
    (same : t.locals[1]? = s.locals[1]?) : Complete p g t ∧ Spans p g args t := by
  have key : ∀ k, exclusive g k = true → k = 1 := by
    intro k ex
    match k with
    | 0 => simp [exclusive,params] at ex
    | 1 => rfl
    | _+2 => simp [exclusive,params] at ex
  have slotEq : slot t 1 = slot s 1 := by simp [slot,same]
  constructor
  · intro k decl ex atSlot
    obtain rfl := key k ex
    rw [slotEq]
    exact lengths.1 _ _ ex atSlot
  · intro k value decl ex arg atSlot slice
    obtain rfl := key k ex
    rw [slotEq]
    exact lengths.2 _ _ _ ex arg atSlot slice

theorem keptCopy (params : g.params = [⟨0,.Ref⟩,⟨1,.RefMut⟩])
    (lengths : Complete p g s ∧ Spans p g args s)
    (actual : Calls.inside g s (.Let 3 (.Use (.Copy 2))) = .ok d) :
    Complete p g d.data ∧ Spans p g args d.data := by
  letI := Goal.meaning p id
  simp only [Calls.inside,Full.perform,Full.compute,bindOk,mustOk,pureOk,Prod.exists] at actual
  obtain ⟨_,_,read,_,put,rfl⟩ := actual
  have same := Goal.stayed rfl read
  subst same
  exact unchanged params lengths (Static.slotNe (Goal.assignSlot put).2 (by decide))

theorem keptLen (params : g.params = [⟨0,.Ref⟩,⟨1,.RefMut⟩])
    (lengths : Complete p g s ∧ Spans p g args s)
    (actual : Calls.inside g s (.Let 4 (.Len ⟨1,[]⟩)) = .ok d) :
    Complete p g d.data ∧ Spans p g args d.data := by
  letI := Goal.meaning p id
  simp only [Calls.inside,Full.perform,Full.compute,bindOk,mustOk,pureOk,Prod.exists] at actual
  obtain ⟨_,_,⟨_,_,eq⟩,_,put,rfl⟩ := actual
  cases eq
  exact unchanged params lengths (Static.slotNe (Goal.assignSlot put).2 (by decide))

theorem keptPair {t' : Store} (params : g.params = [⟨0,.Ref⟩,⟨1,.RefMut⟩])
    (lengths : Complete p g s ∧ Spans p g args s)
    (read₀ : Full.readOperand s (.Copy 3) = some (v₁,t))
    (read₁ : Full.readOperand t (.Copy 4) = some (v₂,t'))
    (sent : Goal.Delivered [] t' r (some 5) v u) :
    Complete p g u ∧ Spans p g args u := by
  letI := Goal.meaning p id
  have e₁ := Goal.stayed rfl read₁
  have e₀ := Goal.stayed rfl read₀
  subst t' t
  obtain ⟨_,_,put,z,stored,eq⟩ := sent
  simp only [List.map_nil,Calls.restore,Option.some.injEq] at put
  subst put
  apply unchanged params lengths
  rw [eq]
  exact Static.slotNe stored (by decide)

variable [Meaning]

theorem lentReturn (selected : selection p slots = true) (idx : p.fns[i]? = some g)
    (inv : Inv slots.contains root p b (pos (l.caller::l.saved) i x n []) (l.data i s))
    (keys : (l.back.map (·.1)).Nodup)
    (rest : machine.rest x = [⟨.Return (some (.Copy source)),site,sp⟩])
    (left : Wrapper.Pending p g l.args (machine.rest x) s (fun _ => False))
    (lengths : Complete p g s ∧ Spans p g l.args s)
    (fresh : spent machine b (pos (l.caller::l.saved) i x n []) = false) (rs : Machine.Tape obs)
    (resume : ∀ v u, Static.Has p false g.ret v → Complete p g s → Spans p g l.args s →
      Promises p g l.args s v → Delivered l.back l.up.store s (some l.dst) v u →
      Calls.shape p ⟨{l.up with store := u},l.input,l.outer,l.space+1⟩ = true →
      I ⟨l.caller,l.saved,n+1⟩ ⟨{l.up with store := u},l.input,l.outer,l.space+1⟩ w) :
    localGoal p b Q I (pos (l.caller::l.saved) i x n [])
      (effectAt machine (Machine.engine obs) p entry ⟨l.data i s,w,rs⟩
        (pos (l.caller::l.saved) i x n []).live.stack) := by
  obtain ⟨f,active⟩ := inv
  have fn : p.fns[i]? = some f := active.standing.fn
  rw [idx] at fn
  cases fn
  have kept : Kept g s := by
    intro k ex
    obtain ⟨_,atSlot,_⟩ := (Option.any_eq_true ..).mp ex
    have low := (List.getElem?_eq_some_iff.mp atSlot).choose
    have lim := Nat.lt_of_lt_of_le low (functionParts active.good).1
    exact Static.hasLive (lengths.1 k _ ex (List.getElem?_eq_getElem lim))
  obtain ⟨st,live,checked⟩ := active.checked
  change Flows p g slots.contains (machine.rest x) st (dest p g slots.contains []) at checked
  obtain ⟨_,found,_⟩ := unroll rest
  rw [rest] at left checked
  obtain ⟨_,one,_⟩ := splitBlock checked
  simp only [stmt,action,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at one
  obtain ⟨_,_,_,_,got,_⟩ := one
  obtain ⟨v,t,read,_⟩ := Static.operandOk live.model got
  have same := Goal.stayed rfl read
  subst t
  have post := Wrapper.finishAny left.suffix kept read
  apply loanReturn (spine := []) selected ⟨g,active⟩ idx rfl rfl rfl keys rfl found read fresh rs
  exact fun u has sent shape => resume v u has lengths.1 lengths.2 post sent shape

#print axioms keptCopy
#print axioms keptLen
#print axioms keptPair
#print axioms lentReturn
end Makoto.S1.HostLive.StaticFlow.Sequence.Nested
