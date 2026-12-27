import HostQuestionSound
import DataGoalCall
import HostStep

/-! Normal form of a host reply without a writable buffer.
    There are two fresh variables, one for the reply and one for the
    new version of the caller's result destination. -/
namespace Makoto.S1.Raw.Full.HostQuestions
open Schema Goal HostLive
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def answer (n : Nat) : Term := .var (.free n (.Int .I64))

def scalarNext (f : Func) (σ : Sym) (n dst : Nat) (args : List Arg)
    (names : List Var) (range : Term) : Sym :=
  ⟨names,σ.facts ++ [(answer n).range .I64,range,(answer (n+1)).eq (answer n)],
    installed f (n+1) [dst] (σ.moved (valued args)).cur⟩

variable {p : Schema.Program} {f g : Func} {s : Store} {σ : Sym}
  {entry : List (Option Term)} {site n dst : Nat} {vers : List Nat} {args : List Arg}
  {ts : List Term} {op : HostOp} {o : Out} {a : HostLive.Site} {range : Term}

private theorem noMut {j l : Nat} (none : muts j args = []) : Arg.Mut ⟨l,[]⟩ ∉ args := by
  induction args generalizing j with
  | nil => simp
  | cons x xs ih =>
    cases x <;> simp only [muts,reduceCtorEq] at none
    all_goals simp [ih none]

theorem noBuffer (ready : Ready p f s (.Call (some a.dst) (.Fn a.callee) args [])
    (readArg p f s) a) (empty : muts 0 args = []) : a.slot = none := by
  cases eq : a.slot with
  | none => rfl
  | some l =>
    obtain ⟨_,call,ok,_⟩ := ready.arguments
    cases call
    have out := ready.output
    rw [eq] at out
    obtain ⟨arg,member,got⟩ := fromActuals ok out
    rw [(readBuffer got).1] at member
    exact False.elim (noMut empty member)

private theorem rendered (ok : scalarClause p op g ts (answer n) = some range) :
    g.ensures.mapM (fun c =>
      render p ⟨ts.map some,ts.map some,some (answer n),[]⟩ true c.prop) = some [range] := by
  unfold scalarClause at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,rest⟩ := ok
  split at rest <;> try contradiction
  rename_i c clauses
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at rest
  obtain ⟨_,known,_,_,rfl⟩ := rest
  rw [clauses,List.mapM_cons,known]
  rfl

private theorem normalized
    (result : g.ret = .Int .I64) (empty : muts 0 args = [])
    (clause : scalarClause p op g ts (answer n) = some range)
    (ok : replyUsing p f entry (some ts) site n vers σ (some dst) g args [] = some o) :
    ∃ names, o.next = some (scalarNext f σ n dst args names range) ∧
      o.used = 2 ∧ o.exits = [] ∧ range.low (n+1) = true := by
  simp only [replyUsing,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.exists,Static.guarded] at ok
  obtain ⟨_,_,_,_,_,_,last,rs,ws,got,xs,hs,after,finals,more,facts,first,cur,made,_,checked,
    ys,vs,_,eqs,equal,rfl⟩ := ok
  rw [result] at got
  simp only [outcome,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at got
  obtain ⟨d,decl,_,⟨ty,_⟩,shapes,shape,rfl,rfl,rfl⟩ := got
  have law : wf p (.Int .I64) (answer n) = some [(answer n).range .I64] := rfl
  change wf p (.Int .I64) (answer n) = some shapes at shape
  rw [law] at shape
  cases shape
  rw [empty] at finals made
  simp only [finalVars,writeBacks,Option.some.injEq,Prod.mk.injEq] at finals made
  obtain ⟨rfl,rfl,rfl⟩ := finals
  obtain ⟨rfl,rfl⟩ := made
  have same : [range] = more := Option.some.inj ((rendered clause).symm.trans facts)
  subst more
  have low : range.low (n+1) = true := by
    simp only [Bool.and_eq_true,List.all_append,List.all_cons] at checked
    exact checked.1.2.2.1
  have names : eqs = [(answer (n+1)).eq (answer n)] := by
    simp [List.mapM_cons,renamed,decl,ty] at equal
    exact equal.symm
  subst eqs
  refine ⟨σ.binders ++ [⟨n,.Int .I64,.reply site⟩] ++ [] ++ ys,?_,by simp,rfl,low⟩
  simp [scalarNext,List.append_assoc,answer]

theorem scalarShape (sig : HostSignatures.accepts op g = true)
    (absent : (HostDispatch.response op).2 = .absent)
    (ok : hostReply p f entry site n vers σ dst g args = some o) :
    muts 0 args = [] ∧ ∃ ts range names,
      HostQuestions.inputs p f σ g 0 g.params args = some ts ∧
      scalarClause p op g ts (answer n) = some range ∧
      o.next = some (scalarNext f σ n dst args names range) ∧
      o.used = 2 ∧ o.exits = [] ∧ range.low (n+1) = true := by
  have ret : g.ret = .Int .I64 := (HostSignatures.exactSignature sig).2.2.1
  simp only [hostReply,HostDispatch.acceptsMetadata sig,Option.bind_eq_bind,Option.bind_some,
    absent,Option.bind_eq_some_iff,Static.guarded,List.isEmpty_iff] at ok
  obtain ⟨_,_,_,_,_,_,_,empty,ts,read,range,clause,done⟩ := ok
  rw [ret] at clause
  obtain ⟨names,next⟩ := normalized ret empty clause done
  exact ⟨empty,ts,range,names,read,clause,next⟩

#print axioms scalarShape
#print axioms noBuffer
end Makoto.S1.Raw.Full.HostQuestions
