import HostQuestionRangeState

/-! Simulation of a generated range check. The two obligations use the
    incoming state. Success introduces two new endpoint versions and
    installs both tickets in the store available to the continuation. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {p : Schema.Program} {f : Func} {s : Store} {σ : Sym} {n site r a b : Nat}
  {vers : List Nat} {lo hi : Schema.Operand} {o : Out} {buf l h : Term}

private theorem fixed (σ : Sym) (left : stays lo = true) (right : stays hi = true) :
    σ.moved [lo,hi] = σ := by cases lo <;> cases hi <;> first | rfl | contradiction

private theorem source {ty : Schema.Ty}
    (place : Goal.place p f σ ⟨r,[]⟩ = some (ty,buf)) (loan : lends p ty byteSlice = true) :
    σ.at r = some buf ∧ ∀ j, indexLocal f j = true → r ≠ j := by
  simp only [Goal.place,Option.bind_eq_bind,Option.bind_eq_some_iff] at place
  obtain ⟨d,decl,_,at',rfl,rfl⟩ := place
  refine ⟨at',?_⟩
  rintro j idx rfl
  obtain ⟨_,known,ty⟩ := declaredIndex idx
  rw [decl] at known
  cases known
  rw [ty] at loan
  contradiction

private theorem rowPath {w : Row} (found : rowAt s ⟨r,[]⟩ = some w) : w.path = [] := by
  simp only [rowAt,cut,locate,resolve,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq] at found
  obtain ⟨_,_,_,⟨_,_,_,rfl,_,_,_,rfl,_⟩,_,_,rfl⟩ := found
  rfl

/-- The facts have exactly the versions used in the next shared loan. -/
private theorem link {τ υ : Sym} {vs us : List Nat} {x : Term}
    (old : σ.low n = true) (atRoot : σ.at r = some buf) (ra : r ≠ a) (rb : r ≠ b)
    (ia : indexLocal f a = true) (ib : indexLocal f b = true) (diff : a ≠ b)
    (first : define p f n vers σ a l = some (τ,vs)) (atA : τ.at a = some x)
    (last : define p f (n+1) vs τ b h (fun y => [x.le y,y.le buf.len]) = some (υ,us)) :
    υ.low (n+2) = true ∧ υ.at r = some buf ∧ υ.at a = some (endpoint n) ∧
    υ.at b = some (endpoint (n+1)) ∧
    checkedLoan υ buf (endpoint n) (endpoint (n+1)) =
      some (.loan buf (endpoint n) (endpoint (n+1))) := by
  obtain ⟨low,cur,one,facts⟩ := indexState ia first old
  rw [one] at atA
  cases atA
  obtain ⟨next,cur',two,more⟩ := indexState ib last low
  refine ⟨next,?_,?_,two,?_⟩
  · rw [Sym.at,cur',List.getElem?_set_ne rb.symm,cur,List.getElem?_set_ne ra.symm]
    exact atRoot
  · rw [Sym.at,cur',List.getElem?_set_ne diff.symm]
    exact one
  · simp [checkedLoan,guard,more,facts]

variable [Meaning] {ℓ : Nat → Nat} {ρ : Valuation} {tot : Bool}

/-- Observations needed to pass a checked byte slice to another call.
    These facts include the two physical tickets and the current local
    versions used by the symbolic pass. -/
structure Linked (p : Schema.Program) (ρ : Valuation) (τ : Sym) (s : Store)
    (n r a b : Nat) (buf : Term) (i j : Int) (width : Nat) : Prop where
  low : τ.low (n+2) = true
  root : τ.at r = some buf
  left : τ.at a = some (endpoint n)
  right : τ.at b = some (endpoint (n+1))
  loan : checkedLoan τ buf (endpoint n) (endpoint (n+1)) =
    some (.loan buf (endpoint n) (endpoint (n+1)))
  first : (endpoint n).val p ρ = .int i
  last : (endpoint (n+1)).val p ρ = .int j
  size : buf.len.val p ρ = .int width
  bounds : 0 ≤ i ∧ i ≤ j ∧ j ≤ width
  leftSlot : s.locals[a]? = some (number i .Usize)
  rightSlot : s.locals[b]? = some (number j .Usize)
  leftCheck : Data.Ticket.mk r [] a width i.toNat ∈ s.tickets
  rightCheck : Data.Ticket.mk r [] b width j.toNat ∈ s.tickets

private theorem values {ty : Schema.Ty} {i j : Int} {w : Row}
    (state : Holds p f ℓ ρ σ s)
    (atLo : Goal.operand σ lo = some l) (atHi : Goal.operand σ hi = some h)
    (typeLo : intOf f lo = some .Usize) (typeHi : intOf f hi = some .Usize)
    (place : Goal.place p f σ ⟨r,[]⟩ = some (ty,buf))
    (good : Sound p tot (rangeGoals σ site buf l h))
    (readLo : readOperand s lo = some (number i .Usize,s))
    (readHi : readOperand s hi = some (number j .Usize,s))
    (found : rowAt s ⟨r,[]⟩ = some w) :
    l.val p ρ = .int i ∧ h.val p ρ = .int j ∧ Data.inRange .Usize i = true ∧
    Data.inRange .Usize j = true ∧ buf.len.val p ρ = .int w.elems.length ∧
    (0 ≤ i ∧ i ≤ j ∧ j ≤ w.elems.length) ∧ w.hi - w.lo = w.elems.length := by
  have left := seesNumber (readSees state.sim atLo .refl readLo).1
  have right := seesNumber (readSees state.sim atHi .refl readHi).1
  have fitLo := (readNumber state.shape .refl typeLo readLo).2
  have fitHi := (readNumber state.shape .refl typeHi readHi).2
  obtain ⟨_,seen,_,row,low,high⟩ := placedRow state.sim state.shape place found
  have length : buf.len.val p ρ = .int w.elems.length := by
    have same : label w.kind = some .list := by
      cases kind : w.kind <;> rw [kind] at row <;> first | rfl | contradiction
    obtain ⟨ds,eq,len,_⟩ := seesNode same seen
    change buf.val p ρ = _ at eq
    rw [Term.valLen,eq,Image.childrenNode,len]
  have one : (l.le h).holds p ρ :=
    good _ (.head _) (.inr (by simp [Sym.raise])) ρ state.fine state.facts
  have two : (h.le buf.len).holds p ρ :=
    good _ (.tail _ (.head _)) (.inr (by simp [Sym.raise])) ρ state.fine state.facts
  rw [Term.holdsLe,left,right,Image.numInt,Image.numInt] at one
  rw [Term.holdsLe,right,length,Image.numInt,Image.numInt] at two
  have pos : 0 ≤ i := (between _ _ |>.mp fitLo).1
  exact ⟨left,right,fitLo,fitHi,length,⟨pos,one,two⟩,by rw [low,high,Nat.sub_zero]⟩

/-- Compositional rule for the two-endpoint statement. It has the
    continuation interface of Goal.simples and additionally establishes
    typing, availability of fresh names and checked loans on success. -/
theorem rangeStep (ok : checkRange p f site n vers σ ⟨r,[]⟩ lo hi a b = some o)
    (left : stays lo = true) (right : stays hi = true)
    (good : Sound p tot o.goals) (old : σ.low n = true) (state : Holds p f ℓ ρ σ s) :
    let k := StmtKind.RangeCheck ⟨r,[]⟩ lo hi a b
    (∀ e, Calls.inside f s k = .error e → ¬Static.Named e) ∧
    ∀ d, Calls.inside f s k = .ok d →
      d.result = none ∧ o.exits = [] ∧ o.used = 2 ∧
      (∀ span, plan p d.advice ⟨k,site,span⟩ = atom d.advice) ∧
      ∃ τ ρ', o.next = some τ ∧ Agree n ρ ρ' ∧ Holds p f ℓ ρ' τ d.data ∧
      ∃ buf i j w, σ.at r = some buf ∧ rowAt s ⟨r,[]⟩ = some w ∧
        readOperand s lo = some (number i .Usize,s) ∧
        readOperand s hi = some (number j .Usize,s) ∧
        d.data.locals[r]? = s.locals[r]? ∧ Linked p ρ' τ d.data n r a b buf i j w.elems.length := by
  simp only [checkRange,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists,Bool.and_eq_true,bne_iff_ne,fixed σ left right] at ok
  obtain ⟨_,⟨⟨⟨_,diff⟩,ia⟩,ib⟩,_,⟨typeLo,typeHi⟩,l,atLo,h,atHi,ty,buf,place,_,loan,
    τ,vs,first,x,atA,υ,us,last,rfl⟩ := ok
  obtain ⟨atRoot,separate⟩ := source place loan
  have ra := separate a ia
  have rb := separate b ib
  obtain ⟨low,cur,one,facts⟩ := indexState ia first old
  have xeq := one.symm.trans atA
  cases xeq
  refine ⟨fun e bad real => ?_,fun d ran => ?_⟩
  · obtain ⟨_,_,i,j,t,u,w,readLo,readHi,found,out⟩ :=
      (performBreaks real.1).mp ((unwritten (by simp)).symm.trans bad)
    cases stayed left readLo
    cases stayed right readHi
    obtain ⟨_,_,_,_,_,bounds,width⟩ :=
      values (site := site) (tot := tot) state atLo atHi typeLo typeHi place good readLo readHi found
    rw [width] at out
    exact out bounds
  · simp only [Calls.inside,Full.perform,Full.measure,bindOk,mustOk,Prod.exists] at ran
    obtain ⟨_,_,_,_,readLo,ran⟩ := ran
    split at ran <;> try contradiction
    rename_i i t eq
    cases eq
    cases stayed left readLo
    simp only [bindOk,mustOk,Prod.exists] at ran
    obtain ⟨_,_,readHi,ran⟩ := ran
    split at ran <;> try contradiction
    rename_i j u eq
    cases eq
    cases stayed right readHi
    simp only [bindOk,mustOk,pureOk] at ran
    obtain ⟨w,found,_,_,v,putLo,z,putHi,rfl⟩ := ran
    obtain ⟨numLo,numHi,fitLo,fitHi,size,bounds,_⟩ :=
      values (site := site) (tot := tot) state atLo atHi typeLo typeHi place good readLo readHi found
    have put := (assignSlot putLo).2
    have put' := (assignSlot putHi).2
    obtain ⟨ρ₁,same,state₁⟩ := indexDefined ia first old state numLo fitLo put (by simp)
    have hi₁ : h.val p ρ₁ = .int j := (Term.sameVal (operandLow old atHi) same).symm.trans numHi
    have x₁ : (endpoint n).val p ρ₁ = .int i := by
      obtain ⟨_,_,_,slot,_,seen⟩ := state₁.sim a _ one
      rw [Static.slotEq put] at slot
      cases slot
      exact seesNumber seen
    have before : buf.low n = true := Sym.lowAt old atRoot
    obtain ⟨ρ₂,same',state₂⟩ := indexDefined ib last low state₁ hi₁ fitHi put' (by
      intro ρ' agree fresh g inside
      have keep : (endpoint n).val p ρ' = .int i :=
        (Term.sameVal (by simp [endpoint,Term.low]) agree).symm.trans x₁
      have preserve := same.trans (agree.less (Nat.le_succ _))
      have length : buf.len.val p ρ' = .int w.elems.length :=
        (Term.sameVal (t := buf.len) before preserve).symm.trans size
      simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
      rcases inside with rfl | rfl
      · rw [Term.holdsLe,keep,fresh,Image.numInt,Image.numInt]; exact bounds.2.1
      · rw [Term.holdsLe,fresh,length,Image.numInt,Image.numInt]; exact bounds.2.2)
    have agree := same.trans (same'.less (Nat.le_succ _))
    have stay : (endpoint n).val p ρ₂ = .int i :=
      (Term.sameVal (by simp [endpoint,Term.low]) same').symm.trans x₁
    obtain ⟨next,root',one',two,loan'⟩ := link old atRoot ra rb ia ib diff first one last
    have y₂ : (endpoint (n+1)).val p ρ₂ = .int j := by
      obtain ⟨_,_,_,slot,_,seen⟩ := state₂.sim b _ two
      rw [Static.slotEq put'] at slot
      cases slot
      exact seesNumber seen
    have width : buf.len.val p ρ₂ = .int w.elems.length :=
      (Term.sameVal (t := buf.len) before agree).symm.trans size
    refine ⟨rfl,rfl,rfl,fun _ => rfl,υ,ρ₂,rfl,agree,?_,buf,i,j,w,atRoot,found,readLo,readHi,?_,
      next,root',one',two,loan',stay,y₂,width,bounds,?_,Static.slotEq (t := z) put',?_,?_⟩
    · exact ⟨state₂.fine,state₂.facts,state₂.sim,state₂.shape,state₂.long⟩
    · exact (Static.slotNe put' rb).trans (Static.slotNe put ra)
    · exact (Static.slotNe put' diff).trans (Static.slotEq put)
    · simp [records,cut,rowPath found]
    · simp [records,cut,rowPath found]

#print axioms rangeStep
end Makoto.S1.Raw.Full.HostQuestions
