import DataPrefix
import DataInvariant

/-! Combine local verification conditions with arbitrary live cuts,
    including runs given too little evaluation fuel. -/
namespace Makoto.S1.Raw.Data.Prefix
open Schema
set_option autoImplicit false
set_option maxHeartbeats 10000000

variable {p : Program} {f : Func} {b : Budget}
variable {I : Invariant.Region} {Q : Invariant.Post}
variable {c z : PC} {s t : Store} {n : Nat} {why : Failure} {i ticks : Nat}

theorem reaches (rule : Invariant.Rule p f b I Q) (start : I c s)
    (path : Live p f b n c s z t) : I z t := by
  induction path with
  | here => exact start
  | @more n c s d z t go later ih =>
    obtain ⟨x,eval,_,dispatch⟩ := rule c s start
    rw [go.1] at eval
    cases eval
    dsimp only at dispatch
    rcases dispatch with ⟨_,_,next⟩|⟨endAt,_⟩
    · exact ih next
    · rw [go.2.2.1] at endAt
      contradiction

theorem noFault (rule : Invariant.Rule p f b I Q) (start : I c s) :
    ¬ Fault p f b c s why := by
  obtain ⟨d,eval,shape,dispatch⟩ := rule c s start
  dsimp only at dispatch
  rcases dispatch with ⟨active,none,_⟩|⟨done,v,some,closed,_⟩
  · simp [Fault,eval,shape,active,none]
  · simp [Fault,eval,shape,done,some,closed]

theorem resume (rule : Invariant.Rule p f b I Q) (start : I c s)
    (shape : typed p f s = true) (distinct : s.inventory.Nodup)
    (path : Live p f b n c s z t) :
    I z t ∧ valid p f s t ∧ ∃ out,
      drive p f b (rank b z + 1) z t = .success out ∧ Q out.value out.memory ∧
      Correct p f b z t out ∧ out.memory.retired.Perm s.inventory ∧ out.memory.retired.Nodup := by
  have inside := reaches rule start path
  have prior := (preserved path shape distinct).1
  obtain ⟨out,ok,post,all,final,unique⟩ :=
    Invariant.contract rule inside prior.2.2.1 (Nat.lt_succ_self _)
  exact ⟨inside,prior,out,ok,post,all,final.trans prior.2.1,unique⟩

theorem onlyExhausted (rule : Invariant.Rule p f b I Q) (start : I c s)
    (bad : drive p f b n c s = .rejected why i ticks) :
    why = .limit ∧ ∃ z t, Live p f b n c s z t ∧ I z t ∧
      i = site z.live.stack ∧ ticks = z.ticks := by
  obtain ⟨k,z,t,bound,path,pos,stop⟩ := locateFailure bad
  have inside := reaches rule start path
  rcases stop with ⟨empty,limit,count⟩|⟨_,_,fault⟩
  · have eq : n = k := by omega
    subst k
    exact ⟨limit,z,t,path,inside,pos,count⟩
  · exact False.elim (noFault rule inside fault)

#print axioms reaches
#print axioms noFault
#print axioms resume
#print axioms onlyExhausted
end Makoto.S1.Raw.Data.Prefix
