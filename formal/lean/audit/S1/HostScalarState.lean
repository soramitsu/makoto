import HostScalarShape
import HostQuestionRangeState

/-! Fresh status and destination names denote the same signed result.
    The new symbolic state still describes every retained live local. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal HostLive
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f : Func} {s out : Store} {σ : Sym}
  {k : StmtKind} {n dst : Nat} {args : List Arg} {names : List Var}
  {a : HostLive.Site} {range : Term} {t : Host.State} {ℓ : Nat → Nat} {ρ : Valuation}

def assignStatus (ρ : Valuation) (n : Nat) (z : Int) : Valuation :=
  (ρ.with (.free n (.Int .I64)) (.int z)).with (.free (n+1) (.Int .I64)) (.int z)

theorem scalarDeclared (dest : resultSlot f dst = true) :
    ∃ d, f.locals[dst]? = some d ∧ d.ty = .Int .I64 := by
  simp only [resultSlot] at dest
  split at dest <;> try contradiction
  rename_i d found
  simp only [Bool.and_eq_true,decide_eq_true_eq] at dest
  exact ⟨d,found,dest.1.1.2⟩

private theorem movedSize (σ : Sym) (os : List Schema.Operand) :
    (σ.moved os).cur.length = σ.cur.length := by
  induction os generalizing σ with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [Sym.moved,ih]

theorem scalarSlot (dest : resultSlot f dst = true) (σ : Sym) (n : Nat) (args : List Arg)
    (names : List Var) (range : Term) :
    (scalarNext f σ n dst args names range).cur.length = σ.cur.length ∧
    (σ.cur.length = f.locals.length →
      (scalarNext f σ n dst args names range).at dst = some (answer (n+1))) := by
  constructor
  · simp [scalarNext,installed,movedSize]
  intro width
  obtain ⟨d,found,ty⟩ := scalarDeclared dest
  have lt : dst < (σ.moved (valued args)).cur.length := by
    rw [movedSize,width]
    exact List.getElem?_eq_some_iff.mp found |>.choose
  simp [Sym.at,scalarNext,installed,List.getElem?_zipIdx,
    List.getElem?_eq_getElem lt,renamed,found,ty,answer]

variable [Meaning]

theorem statusAgree (ρ : Valuation) (n : Nat) (z : Int) :
    Agree n ρ (assignStatus ρ n z) :=
  (Agree.refl.fresh (Nat.le_refl _)).fresh (Nat.le_succ _)

theorem scalarLowNext (old : σ.low n = true) (low : range.low (n+1) = true) :
    (scalarNext f σ n dst args names range).low (n+2) = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro x inside
    simp only [scalarNext,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with his | rfl | rfl | rfl
    · exact lowNext (lowNext (List.all_eq_true.mp (Bool.and_eq_true_iff.mp old).1 x his))
    · simp [Term.range,Term.le,Term.and,Term.low,answer]
    · exact lowNext low
    · simp [Term.low,answer]
  · apply List.all_eq_true.mpr
    rintro (_ | x) inside
    · rfl
    obtain ⟨l,idx⟩ := List.mem_iff_getElem?.mp inside
    have here : ((installed f (n+1) [dst] (σ.moved (valued args)).cur)[l]?).join = some x :=
      Option.join_eq_some_iff.mpr idx
    change x.low (n+2) = true
    rcases installedAt here with ⟨mem,named⟩ | ⟨_,at'⟩
    · have eq := List.mem_singleton.mp mem
      subst l
      simp only [renamed,Option.map_eq_some_iff] at named
      obtain ⟨_,_,rfl⟩ := named
      simp [Term.low]
    · exact lowNext (lowNext (Sym.lowAt old (movedLess (os := valued args) at')))


theorem statusValue (p : Schema.Program) (ρ : Valuation) (n : Nat) (z : Int) :
    (answer n).val p (assignStatus ρ n z) = .int z := by
  simp [answer,assignStatus,Term.valVar,Valuation.with]

theorem versionValue (p : Schema.Program) (ρ : Valuation) (n : Nat) (z : Int) :
    (answer (n+1)).val p (assignStatus ρ n z) = .int z := by
  simp [answer,assignStatus,Term.valVar,Valuation.with]

theorem scalarState (old : σ.low n = true) (state : Holds p f ℓ ρ σ s)
    (ready : HostLive.Ready p f s k (readArg p f s) a)
    (none : a.slot = none) (write : Written s a.dst a.slot a.old t out)
    (bound : -9223372036854775808 ≤ t.status ∧ t.status ≤ 9223372036854775807)
    (fact : range.holds p (assignStatus ρ n t.status)) (names : List Var) (args : List Arg) :
    Holds p f ℓ (assignStatus ρ n t.status) (scalarNext f σ n a.dst args names range) out := by
  have fits : Raw.Data.inRange .I64 t.status = true := by
    simp [Raw.Data.inRange,Raw.Data.signed,Raw.Data.bits]
    omega
  have fit : Fit p true (.Int .I64) (.int t.status) := .int fun _ => fits
  have fine : Typed p (assignStatus ρ n t.status) := (state.fine.with fit.loose).with fit.loose
  have prior := state.move old (statusAgree ρ n t.status) fine
  have valid := typedAfter ready write state.shape
  obtain ⟨d,found,ty⟩ := scalarDeclared ready.destination
  refine ⟨fine,fun x inside => ?_, fun l x at' => ?_,valid,fun l x c ty' at' idx eq => ?_⟩
  · simp only [scalarNext,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with his | rfl | rfl | rfl
    · exact prior.facts _ his
    · rw [rangeHolds,statusValue]
      exact fits
    · exact fact
    · rw [Term.holdsEq,versionValue,statusValue]
  · change ((installed f (n+1) [a.dst] (σ.moved (valued args)).cur)[l]?).join = some x at at'
    rcases installedAt at' with ⟨inside,named⟩ | ⟨far,at'⟩
    · have eq := List.mem_singleton.mp inside
      subst l
      have xt : x = answer (n+1) := by simpa [renamed,found,ty,answer,eq_comm] using named
      subst x
      rw [versionValue]
      exact ⟨d,_,found,write.status,by rw [ty]; exact fit,scalar rfl⟩
    · have at0 : σ.at l = some x := movedLess (σ := σ) (os:=valued args) at'
      obtain ⟨c,v,loc,slot,fit',seen⟩ := prior.sim l x at0
      exact ⟨c,v,loc,(write.other l (by simpa using far) (by simp [none])).trans slot,fit',seen⟩
  · change ((installed f (n+1) [a.dst] (σ.moved (valued args)).cur)[l]?).join = some x at at'
    rcases installedAt at' with ⟨inside,_⟩ | ⟨_,at'⟩
    · have same := List.mem_singleton.mp inside
      subst l
      rw [found] at idx
      cases idx
      rw [ty] at eq
      contradiction
    · exact prior.long l x c ty' (movedLess (σ:=σ) (os:=valued args) at') idx eq

#print axioms scalarSlot
#print axioms scalarLowNext
#print axioms scalarState
end Makoto.S1.Raw.Full.HostQuestions
