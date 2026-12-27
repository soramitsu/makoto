import HostBufferShape
import HostBufferFacts

/-! The new caller names are assigned in local-index order. The
    buffer can be either an array or a slice, and either destination
    can have the lower local index. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal HostLive
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f : Func} {s out : Store} {σ : Sym} {ρ : Valuation}
  {a : HostLive.Site} {args : List Arg} {old : Term} {names : List Var}
  {n l dst : Nat} {ℓ : Nat → Nat} {t : Host.State} {written : Host.Bytes}
  {learned eqs : List Term} {k : StmtKind}

def bufferValue (l : Nat) (t : Host.State) (j : Nat) : Image :=
  if j = l then byteImage t.buf else .int t.status

def withVersions (ρ : Valuation) (f : Func) (n dst l : Nat)
    (t : Host.State) (written : Host.Bytes) : Valuation :=
  (assignBuffer ρ n t.status t.buf written).fill (n+3)
    ((bufferIds l dst).map fun j => (typeAt f j,bufferValue l t j))

theorem bufferId {j : Nat} : j ∈ bufferIds l dst ↔ j = l ∨ j = dst := by
  rw [bufferIds,(List.mergeSort_perm _ _).mem_iff]
  simp

variable [Meaning]

theorem versionsAgree (ρ : Valuation) (f : Func) (n dst l : Nat)
    (t : Host.State) (written : Host.Bytes) :
    Agree n ρ (withVersions ρ f n dst l t written) :=
  (assignBufferAgree ρ n t.status t.buf written).trans (Agree.fill.less (by omega))

theorem bufferState
    (low : σ.low n = true) (state : Holds p f ℓ ρ σ s)
    (ready : HostLive.Ready p f s k (readArg p f s) a)
    (sel : a.slot = some l) (known : σ.at l = some old)
    (typed' : ∃ d, f.locals[l]? = some d ∧ Fit p true d.ty (byteImage t.buf))
    (write : Written s a.dst a.slot a.old t out)
    (bound : -9223372036854775808 ≤ t.status ∧ t.status ≤ 9223372036854775807)
    (small : learned.all (·.low (n+3)) = true)
    (held : ∀ h ∈ learned, h.holds p (assignBuffer ρ n t.status t.buf written))
    (equal : ([(l,bufferTerm (n+1)),(a.dst,answer n)] : List (Nat × Term)).mapM
      (fun (j,x) => (renamed f (n+3) (bufferIds l a.dst) j).map (·.eq x)) = some eqs)
    (args : List Arg) (names : List Var) :
    Holds p f ℓ (withVersions ρ f n a.dst l t written)
      (bufferNext f σ n a.dst l args names learned eqs) out := by
  let W := bufferValue l t
  let ρ₁ := assignBuffer ρ n t.status t.buf written
  let ρ₂ := withVersions ρ f n a.dst l t written
  have keep : Agree (n+3) ρ₁ ρ₂ := .fill
  have same : Agree n ρ ρ₂ := versionsAgree ..
  have dst := scalarDeclared ready.destination
  have ne := (ready.source l sel).2
  have fits : Fit p true (.Int .I64) (.int t.status) :=
    .int (fun _ => by simp [Data.inRange,Data.signed,Data.bits]; omega)
  have real : ∀ j ∈ bufferIds l a.dst, Real p f out j (W j) := by
    intro j member
    rcases bufferId.mp member with rfl | rfl
    · obtain ⟨d,decl,fit⟩ := typed'
      simp only [W,bufferValue,if_true]
      exact ⟨d,_,decl,write.buffer _ sel,fit,bytesSeen _⟩
    · obtain ⟨d,decl,ty⟩ := dst
      simp only [W,bufferValue,if_neg (Ne.symm ne)]
      exact ⟨d,_,decl,write.status,by rw [ty]; exact fits,scalar rfl⟩
  have fine : Typed p ρ₂ := by
    refine (assignBufferTyped state.fine n t.status t.buf written).fill ?_
    intro x member
    obtain ⟨j,here,rfl⟩ := List.mem_map.mp member
    obtain ⟨c,_,decl,_,fit,_⟩ := real j here
    simpa [W,typeAt,decl] using fit.loose
  have prior := state.move low same fine
  refine ⟨fine,fun x inside => ?_,fun j x at' => ?_,typedAfter ready write state.shape,
    fun j x c ty at' idx eq => ?_⟩
  · simp only [bufferNext,List.mem_append] at inside
    rcases inside with (his | his) | his
    · exact prior.facts x his
    · exact (Term.sameHolds (List.all_eq_true.mp small x his) keep).mp (held x his)
    · simp only [List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq,Option.map_eq_some_iff] at equal
      obtain ⟨_,⟨buf,bnamed,rfl⟩,_,⟨_,⟨res,rnamed,rfl⟩,_,rfl,rfl⟩,rfl⟩ := equal
      simp only [List.mem_cons,List.not_mem_nil,or_false] at his
      rcases his with rfl | rfl
      · have below : (bufferTerm (n+1)).low (n+3) = true := by simp [bufferTerm,Term.low]
        rw [Term.holdsEq,withVersions,renamedVal bnamed (bufferId.mpr (.inl rfl))]
        refine Eq.trans ?_ (Term.sameVal below keep)
        simp only [bufferValue,if_true]
        exact (bufferFinal ..).symm
      · have below : (answer n).low (n+3) = true := by simp [answer,Term.low]
        rw [Term.holdsEq,withVersions,renamedVal rnamed (bufferId.mpr (.inr rfl))]
        refine Eq.trans ?_ (Term.sameVal below keep)
        simp only [bufferValue,if_neg (Ne.symm ne)]
        exact (bufferStatus ..).symm
  · change ((installed f (n+3) (bufferIds l a.dst)
      ((σ.moved (valued args)).cur.set l none))[j]?).join = some x at at'
    rcases installedAt at' with ⟨inside,named⟩ | ⟨far,at'⟩
    · rw [withVersions,renamedVal named inside]
      exact real j inside
    · have diff := (atUnset at').1
      obtain ⟨d,v,loc,slot,fit,seen⟩ :=
        prior.sim j x (movedLess (σ:=σ) (os:=valued args) (atUnset at').2)
      have away : j ≠ a.dst := fun eq => far (bufferId.mpr (.inr eq))
      exact ⟨d,v,loc,(write.other j away (by simp [sel,Ne.symm diff])).trans slot,fit,seen⟩
  · change ((installed f (n+3) (bufferIds l a.dst)
      ((σ.moved (valued args)).cur.set l none))[j]?).join = some x at at'
    rcases installedAt at' with ⟨inside,named⟩ | ⟨_,at'⟩
    · rw [withVersions,renamedVal named inside]
      rcases bufferId.mp inside with rfl | rfl
      · have before := oldBytes prior.sim known (ready.source _ sel).1
        have original := prior.long _ old c ty known idx eq
        rw [before,byteImageLength] at original
        simp only [bufferValue,if_true,byteImageLength,write.bufferLength,original]
      · obtain ⟨d,decl,ty'⟩ := dst
        rw [idx] at decl
        cases decl
        rw [eq] at ty'
        contradiction
    · exact prior.long j x c ty (movedLess (σ:=σ) (os:=valued args) (atUnset at').2) idx eq

#print axioms bufferState
end Makoto.S1.Raw.Full.HostQuestions
