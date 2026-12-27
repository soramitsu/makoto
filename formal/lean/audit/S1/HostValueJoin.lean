import HostLoanJoin

/-! Resume a host caller after an ordinary local call. Apart from the
    separate shared-range case, the two walks use the same operands.
    In particular a value operand may move out of the caller's store. -/
namespace Makoto.S1.HostLive.StaticFlow.Wrapper
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f g : Func} {dst i site : Nat}
  {sp : Schema.Span} {args vs : List Full.Value} {tail : Block} {s t : Store}
  {R : Store → Prop} {data : Full.Value} {op : Schema.Operand}

def standardArg : Arg → Bool
  | .Shared ⟨_,[.Range _ _]⟩ => false
  | _ => true

private theorem standardPass (p : Schema.Program) (f : Func) (σ : Sym) (g : Func) (k : Nat)
    (m : ParamMode) (a : Arg) (ok : standardArg a = true) :
    HostQuestions.pass p f σ g k m a = Goal.passes p f σ g k m a := by
  unfold HostQuestions.pass
  split <;> first | rfl | contradiction

private theorem standardInputs (p : Schema.Program) (f : Func) (σ : Sym) (g : Func)
    (k : Nat) (qs : List Param) (actuals : List Arg) (ok : actuals.all standardArg = true) :
    HostQuestions.inputs p f σ g k qs actuals = Goal.passed p f σ g k qs actuals := by
  induction qs generalizing k actuals with
  | nil => cases actuals <;> rfl
  | cons q qs ih =>
    cases actuals with
    | nil => rfl
    | cons a rest =>
      obtain ⟨first,more⟩ := Bool.and_eq_true_iff.mp ok
      rw [HostQuestions.inputs,Goal.passed,standardPass p f σ g k q.mode a first,
        ih (k+1) rest more]

variable [Meaning]

theorem standardCall {actuals : List Arg} {looks : Calls.Loans} {back : Calls.Targets}
    (left : Pending p f args
      (⟨.Call (some dst) (.Fn i) actuals [],site,sp⟩::tail) s R)
    (atSlot : p.fns[i]? = some g) (ordinary : g.intrinsic = none)
    (standard : actuals.all standardArg = true)
    (given : Calls.lend p (Calls.elems p g) s 0 g.params actuals = some (vs,looks,back,t)) :
    Goal.Requires p g vs ∧ ∀ v r u, Static.Has p false g.ret v →
      Goal.Complete p g r → Goal.Spans p g vs r → Goal.Promises p g vs r v →
      Goal.Delivered back t r (some dst) v u → Full.typed p f u = true →
      Pending p f args tail u R := by
  obtain ⟨entry,n,vers,σ,o,ρ,ℓ,step,good,h,_,done⟩ := left.headStep
  obtain ⟨old,_,ts,ins,reply⟩ := ordinaryReply atSlot ordinary step
  rw [standardInputs _ _ _ _ _ _ _ standard] at ins
  have ok : replyTo p f entry site n vers σ (some dst) g actuals [] = some o := by
    rw [replyTo,ins]; exact reply
  obtain ⟨_,_,ts',asks,down,τ,known,demand,_,goals',next,_,rest⟩ :=
    repliedTo (looks := looks) (back := back) h old ok
  rw [goals'] at good
  obtain ⟨len,sees,live,_,_,shorts,_⟩ := lentSees (firm h.sim h.shape) known given
  have same : ∀ (k : Nat) a v, ts'[k]? = some a → vs[k]? = some v → a.val p ρ = image v :=
    fun k a v one two => seesImage (sees k a v one two) (live v (List.mem_of_getElem? two))
  have within : Within p g vs := fun k v d ty at' decl eq => by
    have lt := (List.getElem?_eq_some_iff.mp at').choose
    have here := List.getElem?_eq_getElem (l := ts') (i := k) (by rwa [len])
    exact (shorts k _ v d ty here at' (by simpa using decl) eq).1
  have shown := showsArgs len same
  refine ⟨⟨within,demanded demand good.left h
    ⟨shown,shown,by simp,fun i t eq => by simp at eq⟩⟩,?_⟩
  intro v r u value complete spans post deliver shape
  obtain ⟨ρ',more,holds⟩ := rest vs t v r u given value complete spans post deliver shape
  exact done τ next u ρ' more holds

/-- One value argument, with no exclusive loan to restore at return. -/
theorem valueCall
    (left : Pending p f args
      (⟨.Call (some dst) (.Fn i) [.Value op] [],site,sp⟩::tail) s R)
    (atSlot : p.fns[i]? = some g) (ordinary : g.intrinsic = none)
    (params : g.params = [⟨0,.Value⟩])
    (read : Full.readOperand s op = some (data,t)) :
    Goal.Requires p g [data] ∧ ∀ v r u, Static.Has p false g.ret v →
      Goal.Promises p g [data] r v → Goal.Delivered [] t r (some dst) v u →
      Full.typed p f u = true → Pending p f args tail u R := by
  have given : Calls.lend p (Calls.elems p g) s 0 g.params [.Value op] =
      some ([data],[],[],t) := by simp [params,Calls.lend,Calls.pass,read]
  obtain ⟨pre,after⟩ := standardCall left atSlot ordinary rfl given
  have noMut : ∀ j, exclusive g j = false := by
    intro j
    cases j <;> simp [exclusive,params]
  exact ⟨pre,fun v r u value =>
    after v r u value (by simp [Complete,noMut]) (by simp [Spans,noMut])⟩

#print axioms standardCall
#print axioms valueCall
end Makoto.S1.HostLive.StaticFlow.Wrapper
