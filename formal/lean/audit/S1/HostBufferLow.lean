import HostBufferShape

/-! Neither incoming locals nor the renamed buffer and status can
    mention any variable in the next allocation of names. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

private theorem moveWidth (σ : Sym) (os : List Schema.Operand) :
    (σ.moved os).cur.length = σ.cur.length := by
  induction os generalizing σ with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [Sym.moved,ih]

theorem bufferWidth (f : Func) (σ : Sym) (n dst l : Nat) (args : List Arg)
    (names : List Var) (learned eqs : List Term) :
    (bufferNext f σ n dst l args names learned eqs).cur.length = σ.cur.length := by
  simp [bufferNext,installed,moveWidth]

variable {f : Func} {σ : Sym} {n dst l : Nat} {args : List Arg}
  {names : List Var} {learned eqs : List Term}

private theorem versionLow [Meaning] {i : Nat} {a : Term}
    (inside : i ∈ bufferIds l dst) (name : renamed f (n+3) (bufferIds l dst) i = some a) :
    a.low (n+5) = true := by
  have idx : (bufferIds l dst).idxOf i < 2 := by
    have atSlot := List.getElem?_eq_some_iff.mp (spotOf inside) |>.choose
    simpa [bufferIds] using atSlot
  obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp name
  simp only [Term.low,decide_eq_true_eq]
  omega

private theorem equationsLow [Meaning]
    (equal : ([(l,bufferTerm (n+1)),(dst,answer n)] : List (Nat × Term)).mapM
      (fun (k,t) => (renamed f (n+3) (bufferIds l dst) k).map (·.eq t)) = some eqs) :
    eqs.all (·.low (n+5)) = true := by
  simp only [List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Option.map_eq_some_iff] at equal
  obtain ⟨_,⟨x,hx,rfl⟩,_,⟨_,⟨y,hy,rfl⟩,_,rfl,rfl⟩,rfl⟩ := equal
  have a := versionLow (by simp [bufferIds]) hx
  have b := versionLow (by simp [bufferIds]) hy
  simp [Term.eq,Term.low,a,b,bufferTerm,answer]

theorem bufferLowNext [Meaning] (old : σ.low n = true) (low : learned.all (·.low (n+3)) = true)
    (equal : ([(l,bufferTerm (n+1)),(dst,answer n)] : List (Nat × Term)).mapM
      (fun (k,t) => (renamed f (n+3) (bufferIds l dst) k).map (·.eq t)) = some eqs) :
    (bufferNext f σ n dst l args names learned eqs).low (n+5) = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro x inside
    simp only [bufferNext,List.mem_append] at inside
    rcases inside with (prior | fresh) | eqn
    · have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp old).1 x prior
      exact lowNext (lowNext (lowNext (lowNext (lowNext h))))
    · exact lowNext (lowNext (List.all_eq_true.mp low x fresh))
    · exact List.all_eq_true.mp (equationsLow equal) x eqn
  · apply List.all_eq_true.mpr
    rintro (_ | x) inside
    · rfl
    obtain ⟨i,idx⟩ := List.mem_iff_getElem?.mp inside
    have here : ((installed f (n+3) (bufferIds l dst)
        ((σ.moved (valued args)).cur.set l none))[i]?).join = some x :=
      Option.join_eq_some_iff.mpr idx
    rcases installedAt here with ⟨mem,decl⟩ | ⟨_,previous⟩
    · exact versionLow mem decl
    · have keep := Sym.lowAt old (movedLess (os := valued args) (atUnset previous).2)
      exact lowNext (lowNext (lowNext (lowNext (lowNext keep))))

#print axioms bufferLowNext
#print axioms bufferWidth
end Makoto.S1.Raw.Full.HostQuestions
