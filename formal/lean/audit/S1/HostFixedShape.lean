import HostBufferShape
import HostQuestionFixedFacts

/-! Normal form of a status and a fixed-length output with its
    input tuple. The operation and buffer declaration come from the
    checked call. The tuple and expansion come from the generator. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {σ : Sym}
  {entry : List (Option Term)} {site n dst : Nat} {vers : List Nat} {args : List Arg}
  {ts : List Term} {op : HostOp} {o : Out}

theorem fixedShape (sig : HostSignatures.accepts op g = true)
    (included : op ∈ Fixed.operations)
    (decl : ∀ i l, muts 0 args = [(i,some ⟨l,[]⟩)] → ∃ d, g.locals[i]? = some d ∧ d.ty = byteSlice)
    (ok : hostReply p f entry site n vers σ dst g args = some o) :
    ∃ i l ts old ws after binders clauses more eqs names tupleArgs,
      muts 0 args = [(i,some ⟨l,[]⟩)] ∧
      HostQuestions.inputs p f σ g 0 g.params args = some ts ∧ ts[i]? = some old ∧
      after[i]? = some (some (bufferTerm (n+1))) ∧
      wf p byteSlice (bufferTerm (n+1)) = some ws ∧
      Fixed.expand p op site (n+2) ts after (answer n) [(i,some ⟨l,[]⟩)] clauses = some (binders,more) ∧
      Fixed.tuple op ts = some tupleArgs ∧
      ([(l,bufferTerm (n+1)),(dst,answer n)] : List (Nat × Term)).mapM
        (fun (k,t) => (renamed f (n+3) (bufferIds l dst) k).map (·.eq t)) = some eqs ∧
      o.next = some (bufferNext f σ n dst l args names
        ([(answer n).range .I64] ++ (ws ++ [(bufferTerm (n+1)).len.eq old.len]) ++ more) eqs) ∧
      o.used = 5 ∧ o.exits = [] ∧ o.goals = [] ∧
      ([(answer n).range .I64] ++ (ws ++ [(bufferTerm (n+1)).len.eq old.len]) ++ more).all
        (·.low (n+3)) = true := by
  have win : ∃ k, (HostDispatch.response op).2 = .fixed k := by
    simp only [Fixed.operations,List.mem_cons,List.not_mem_nil,or_false] at included
    rcases included with h | h | h | h | h | h <;> subst op <;> exact ⟨_,rfl⟩
  obtain ⟨k,isFixed⟩ := win
  have ret : g.ret = .Int .I64 := (HostSignatures.exactSignature sig).2.2.1
  simp only [hostReply,HostDispatch.acceptsMetadata sig,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,isFixed] at ok
  obtain ⟨_,_,_,_,_,_,ok⟩ := ok
  simp only [windowReply,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,isFixed] at ok
  obtain ⟨_,_,ts,read,last,rs,ws,got,rest⟩ := ok
  rw [ret] at got
  obtain ⟨rfl,rfl,rfl⟩ := bufferOutcome got
  simp only [Option.bind_eq_some_iff,Option.pure_def,Prod.exists,List.length_singleton,
    Option.some.injEq,Static.guarded] at rest
  obtain ⟨xs,hs,after,finals,clauses,rendered,fresh,more,window,news,cur,made,_,checked,
    ys,vs,_,eqs,equal,rfl⟩ := rest
  obtain ⟨i,l,_,old,_,tupleArgs,_,_,target,input,_,tuple,_,names,_⟩ := Fixed.expanded window
  obtain ⟨d,atDecl,ty⟩ := decl i l target
  rw [target] at finals made window
  obtain ⟨ws,wf',len,rfl,afterAt⟩ := bufferFinalVars atDecl ty input finals
  obtain ⟨rfl,rfl⟩ := bufferBack atDecl ty made
  subst fresh
  rw [len] at window
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.length_cons,
    List.length_nil,len,Bool.and_eq_true] at equal checked ⊢
  refine ⟨i,l,ts,old,ws,after,_,clauses,more,eqs,_,tupleArgs,target,read,input,afterAt,wf',window,tuple,
    equal,rfl,?_,trivial,trivial,checked.1.2⟩
  simp

#print axioms fixedShape
end Makoto.S1.Raw.Full.HostQuestions
