import LoanControl

namespace Makoto.S1.Control
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {S Op C V : Type} {m : Model S Op C V} {o : Nat → C}
  {a b : Tree Op} {q : Post S V} {s : S} {i j : Nat} {h : Op}

theorem seq_total (first : Total m o a (chain q (pre m b q)) s i)
    (rest : ∀ {t : S} {j : Nat}, pre m b q t → Total m o b q t j) :
    Total m o (.seq a b) q s i := by
  obtain ⟨⟨label,t,j⟩,post,n,ha⟩ := first
  cases label with
  | normal =>
    obtain ⟨r,goal,k,hb⟩ := rest (j := j) post
    refine ⟨r,goal,max n k + 1,?_⟩
    rintro (_|f) bound
    · omega
    · simp [eval,ha f (by omega),hb f (by omega)]
  | ret v | jump b d =>
    refine ⟨⟨_,t,j⟩,post,n+1,?_⟩
    rintro (_|f) bound
    · omega
    · simp [eval,ha f (by omega)]

theorem loop_total (valid : pre m (.loop h j a) q s)
    (body : ∀ {p : Post S V} {t : S} {i : Nat}, pre m a p t → Total m o a p t i) :
    Total m o (.loop h j a) q s i := by
  obtain ⟨inv,⟨k,live⟩,step⟩ := valid
  induction k using Nat.strongRecOn generalizing s i with
  | ind k ih =>
    obtain ⟨t,cond,hd,test,after⟩ := step k s live (o i)
    cases cond with
    | false =>
      simp only [Bool.false_eq_true,if_false] at after
      refine ⟨proceed t (i+1),after,1,?_⟩
      rintro (_|f) bound
      · omega
      · simp [eval,hd,test]
    | true =>
      simp only [if_true] at after
      obtain ⟨⟨e,u,r⟩,post,n,ha⟩ := body (i := i+1) after
      have resume (live' : ∃ l, l < k ∧ inv l u) :
          Total m o (.loop h j a) q u r := by
        obtain ⟨l,lt,inv'⟩ := live'
        exact ih l lt inv'
      cases e with
      | ret v =>
        refine ⟨⟨.ret v,u,r⟩,post,n+1,?_⟩
        rintro (_|f) bound
        · omega
        · simp [eval,hd,test,ha f (by omega)]
      | normal =>
        obtain ⟨result,goal,bound,hb⟩ := resume post
        refine ⟨result,goal,max n bound + 1,?_⟩
        rintro (_|f) fuel
        · omega
        · simp [eval,hd,test,ha f (by omega),hb f (by omega)]
      | jump b d =>
        cases d with
        | succ d =>
          refine ⟨⟨.jump b d,u,r⟩,post,n+1,?_⟩
          rintro (_|f) bound
          · omega
          · simp [eval,hd,test,ha f (by omega)]
        | zero =>
          cases b with
          | true =>
            refine ⟨proceed u r,post,n+1,?_⟩
            rintro (_|f) bound
            · omega
            · simp [eval,hd,test,ha f (by omega)]
          | false =>
            obtain ⟨result,goal,bound,hb⟩ := resume post
            refine ⟨result,goal,max n bound + 1,?_⟩
            rintro (_|f) fuel
            · omega
            · simp [eval,hd,test,ha f (by omega),hb f (by omega)]

theorem sound (valid : pre m a q s) : Total m o a q s i := by
  induction a generalizing q s i with
  | skip =>
    refine ⟨proceed s i,valid,1,?_⟩
    rintro (_|f) bound
    · omega
    · rfl
  | run a =>
    obtain ⟨t,ha,post⟩ := valid (o i)
    refine ⟨proceed t (i+1),post,1,?_⟩
    rintro (_|f) bound
    · omega
    · simp [eval,ha]
  | jump b d =>
    refine ⟨⟨.jump b d,s,i⟩,valid,1,?_⟩
    rintro (_|f) bound
    · omega
    · rfl
  | stop slot =>
    cases slot with
    | none =>
      refine ⟨⟨.ret none,s,i⟩,valid,1,?_⟩
      rintro (_|f) bound
      · omega
      · rfl
    | some j =>
      obtain ⟨v,read,post⟩ := valid
      refine ⟨⟨.ret (some v),s,i⟩,post,1,?_⟩
      rintro (_|f) bound
      · omega
      · simp [eval,read]
  | branch j a b left right =>
    obtain ⟨cond,test,ok⟩ := valid
    have branch : Total m o (if cond then a else b) q s i := by
      cases cond
      · exact right (by simpa using ok)
      · exact left (by simpa using ok)
    obtain ⟨r,post,k,run⟩ := branch
    refine ⟨r,post,k+1,?_⟩
    rintro (_|f) bound
    · omega
    · simp [eval,test,run f (by omega)]
  | seq a b first rest => exact seq_total (first valid) (fun ok => rest ok)
  | loop h j a body => exact loop_total valid (fun ok => body ok)

#print axioms seq_total
#print axioms loop_total
#print axioms sound
end Makoto.S1.Control
