import HostScalarStep

/-! Normal form of a host reply writing a single checked buffer.
    Five fresh names cover status, the final referent, a written window
    and two caller locals in sorted order. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def regularWindow : Host.Window → Bool
  | .count | .offset | .all | .stat => true
  | _ => false

def bufferTerm (n : Nat) : Term := .var (.free n byteSlice)

def bufferIds (l dst : Nat) := [l,dst].mergeSort fun a b => decide (a ≤ b)

def bufferNext (f : Func) (σ : Sym) (n dst l : Nat) (args : List Arg)
    (names : List Var) (learned eqs : List Term) : Sym :=
  ⟨names,σ.facts ++ learned ++ eqs,
    installed f (n+3) (bufferIds l dst) ((σ.moved (valued args)).cur.set l none)⟩

variable {p : Schema.Program} {f g : Func} {σ : Sym}
  {entry : List (Option Term)} {site n dst : Nat} {vers : List Nat} {args : List Arg}
  {ts : List Term} {op : HostOp} {o : Out}

theorem bufferOutcome {last : List (Nat × Term)} {rs : List Var} {ws : List Term}
    (got : outcome p f site n (some dst) (.Int .I64) = some (last,rs,ws)) :
    last = [(dst,answer n)] ∧ rs = [⟨n,.Int .I64,.reply site⟩] ∧ ws = [(answer n).range .I64] := by
  simp only [outcome,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at got
  obtain ⟨_,_,_,_,shapes,shape,rfl,rfl,rfl⟩ := got
  have law : wf p (.Int .I64) (answer n) = some [(answer n).range .I64] := rfl
  change wf p (.Int .I64) (answer n) = some shapes at shape
  rw [law] at shape
  cases shape
  exact ⟨rfl,rfl,rfl⟩

theorem bufferFinalVars {i l : Nat} {d : LocalDecl} {old : Term}
    {xs : List Var} {hs : List Term} {after : List (Option Term)}
    (atDecl : g.locals[i]? = some d) (ty : d.ty = byteSlice) (read : ts[i]? = some old)
    (made : finalVars p g site ts (n+1) 0 [(i,some ⟨l,[]⟩)] (ts.map some) = some (xs,hs,after)) :
    ∃ ws, wf p byteSlice (bufferTerm (n+1)) = some ws ∧ xs.length = 1 ∧
      hs = ws ++ [(bufferTerm (n+1)).len.eq old.len] ∧
      after[i]? = some (some (bufferTerm (n+1))) := by
  simp only [finalVars,atDecl,read,ty,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,List.append_nil] at made
  obtain ⟨ws,ok,rfl,h,rfl⟩ := made
  have lt : i < ts.length := (List.getElem?_eq_some_iff.mp read).choose
  exact ⟨ws,ok,rfl,h.symm,by simp [lt,bufferTerm]⟩

theorem bufferBack {i l : Nat} {d : LocalDecl}
    {news : List (Nat × Term)} {cur : List (Option Term)}
    (atDecl : g.locals[i]? = some d) (ty : d.ty = byteSlice)
    (made : writeBacks p f g ts (n+1) [(i,some ⟨l,[]⟩)] σ = some (news,cur)) :
    news = [(l,bufferTerm (n+1))] ∧ cur = σ.cur.set l none := by
  simp only [writeBacks,atDecl,ty,rebuild,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at made
  obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl⟩ := made
  exact ⟨rfl,rfl⟩

theorem bufferShape (sig : HostSignatures.accepts op g = true)
    (regular : regularWindow (HostDispatch.response op).2 = true)
    (decl : ∀ i l, muts 0 args = [(i,some ⟨l,[]⟩)] → ∃ d, g.locals[i]? = some d ∧ d.ty = byteSlice)
    (ok : hostReply p f entry site n vers σ dst g args = some o) :
    ∃ i l ts old ws after binders clauses more eqs names,
      muts 0 args = [(i,some ⟨l,[]⟩)] ∧
      HostQuestions.inputs p f σ g 0 g.params args = some ts ∧ ts[i]? = some old ∧
      after[i]? = some (some (bufferTerm (n+1))) ∧
      wf p byteSlice (bufferTerm (n+1)) = some ws ∧
      expand op site (n+2) ts after (answer n) [(i,some ⟨l,[]⟩)] clauses = some (binders,more) ∧
      ([(l,bufferTerm (n+1)),(dst,answer n)] : List (Nat × Term)).mapM
        (fun (k,t) => (renamed f (n+3) (bufferIds l dst) k).map (·.eq t)) = some eqs ∧
      o.next = some (bufferNext f σ n dst l args names
        ([(answer n).range .I64] ++ (ws ++ [(bufferTerm (n+1)).len.eq old.len]) ++ more) eqs) ∧
      o.used = 5 ∧ o.exits = [] ∧ o.goals = [] ∧
      ([(answer n).range .I64] ++ (ws ++ [(bufferTerm (n+1)).len.eq old.len]) ++ more).all
        (·.low (n+3)) = true := by
  have ret : g.ret = .Int .I64 := (HostSignatures.exactSignature sig).2.2.1
  simp only [hostReply,HostDispatch.acceptsMetadata sig,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,ok⟩ := ok
  split at ok
  · rename_i absent
    rw [absent] at regular
    contradiction
  simp only [windowReply,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨_,_,ts,read,last,rs,ws,got,rest⟩ := ok
  rw [ret] at got
  obtain ⟨rfl,rfl,rfl⟩ := bufferOutcome got
  simp only [Option.bind_eq_some_iff,Option.pure_def,Prod.exists,List.length_singleton] at rest
  obtain ⟨xs,hs,after,finals,clauses,rendered,rest⟩ := rest
  split at rest
  · rename_i _ fixed
    rw [fixed] at regular
    contradiction
  simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.exists,Static.guarded] at rest
  obtain ⟨fresh,more,window,news,cur,made,_,checked,ys,vs,_,eqs,equal,rfl⟩ := rest
  obtain ⟨i,l,range,old,_,_,_,target,input,_,_,_,_,names,_⟩ := expanded window
  obtain ⟨d,atDecl,ty⟩ := decl i l target
  rw [target] at finals made window
  obtain ⟨ws,wf',len,rfl,afterAt⟩ := bufferFinalVars atDecl ty input finals
  obtain ⟨rfl,rfl⟩ := bufferBack atDecl ty made
  subst fresh
  rw [len] at window
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.length_cons,
    List.length_nil,len,Bool.and_eq_true] at equal checked ⊢
  refine ⟨i,l,ts,old,ws,after,_,clauses,more,eqs,_,target,read,input,afterAt,wf',window,
    equal,rfl,?_,trivial,trivial,checked.1.2⟩
  simp

#print axioms bufferShape
end Makoto.S1.Raw.Full.HostQuestions
