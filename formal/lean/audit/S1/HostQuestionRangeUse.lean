import HostQuestionRangeLoan

/-! Compose a range check with its shared argument. Supply the incoming
    byte slot and the callee declaration. The proof derives which term
    and bytes the symbolic and executable readers actually produce. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable [Meaning] {p : Schema.Program} {f g : Func} {s : Store} {σ τ : Sym}
  {r a b n site k width : Nat} {vers : List Nat} {lo hi : Schema.Operand}
  {i j : Int} {bs : Host.Bytes} {buf : Term} {o : Out} {ℓ : Nat → Nat}
  {ρ : Valuation} {tot : Bool}

/-- The endpoint versions and all three loan facts are present at once. -/
theorem checkedPass (ok : checkRange p f site n vers σ ⟨r,[]⟩ lo hi a b = some o)
    (link : Linked p ρ τ s n r a b buf i j width)
    (slot : ∃ d, g.locals[k]? = some d ∧ d.ty = byteSlice) :
    pass p f τ g k .Ref (.Shared ⟨r,[.Range a b]⟩) =
      some (.loan buf (endpoint n) (endpoint (n+1))) := by
  simp only [checkRange,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Prod.exists,Bool.and_eq_true,bne_iff_ne] at ok
  obtain ⟨_,⟨⟨⟨_,diff⟩,ia⟩,ib⟩,_,_,_,_,_,_,_,_,place,_,lend,_⟩ := ok
  simp only [Goal.place,Option.bind_eq_bind,Option.bind_eq_some_iff] at place
  obtain ⟨d,decl,_,_,rfl,rfl⟩ := place
  obtain ⟨c,callee,ty⟩ := slot
  simp [pass,diff,ia,ib,decl,callee,ty,lend,guard,link.root,link.left,link.right,link.loan]

/-- The two incoming questions exclude every named fault of the
    range check. On success the next state suffices to lend this
    exact slice, including when the slice is empty. -/
theorem rangeUse (ok : checkRange p f site n vers σ ⟨r,[]⟩ lo hi a b = some o)
    (left : stays lo = true) (right : stays hi = true)
    (good : Sound p tot o.goals) (old : σ.low n = true) (state : Holds p f ℓ ρ σ s)
    (base : ByteLocal f s r bs) (slot : ∃ d, g.locals[k]? = some d ∧ d.ty = byteSlice) :
    let stmt := StmtKind.RangeCheck ⟨r,[]⟩ lo hi a b
    let q := Schema.Place.mk r [.Range a b]
    (∀ e, Calls.inside f s stmt = .error e → ¬Static.Named e) ∧
    ∀ d, Calls.inside f s stmt = .ok d →
      ∃ τ ρ' i j buf t, o.next = some τ ∧ Agree n ρ ρ' ∧ Holds p f ℓ ρ' τ d.data ∧
        readOperand s lo = some (number i .Usize,s) ∧ readOperand s hi = some (number j .Usize,s) ∧
        ByteLocal f d.data r bs ∧ Linked p ρ' τ d.data n r a b buf i j bs.length ∧
        pass p f τ g k .Ref (.Shared q) = some t ∧
        let ys := (bs.take j.toNat).drop i.toNat
        t.val p ρ' = bytes (HostBuffers.integers ys) ∧ (t.len.val p ρ').num = j - i ∧
        readArg p f d.data (.Shared q) = some (.shared ys) ∧
        view d.data q true = some (encode ys) ∧ RangeSource f d.data q ys := by
  obtain ⟨safe,advance⟩ := rangeStep ok left right good old state
  refine ⟨safe,fun d ran => ?_⟩
  obtain ⟨_,_,_,_,τ,ρ',next,same,after,buf,i,j,w,_,_,first,last,stay,linked⟩ := advance d ran
  have live : ByteLocal f d.data r bs := ⟨stay.trans base.1,base.2⟩
  have ready := checkedPass ok linked slot
  obtain ⟨width,exactBytes⟩ := loanAfter after linked live ready
  rw [width] at linked
  exact ⟨τ,ρ',i,j,buf,_,next,same,after,first,last,live,linked,ready,exactBytes⟩

#print axioms checkedPass
#print axioms rangeUse
end Makoto.S1.Raw.Full.HostQuestions
