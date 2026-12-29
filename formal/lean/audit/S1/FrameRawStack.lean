import FrameRawArguments

/-! A suspended frame remembers the checked call instruction, not a
    postcondition on the interpreter. The signature fixes which types a
    callee is allowed to copy back into its parent. -/

namespace NativeProof.Frames.Raw
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 800000

def Checked (p : Program) (fs : Signatures) : Prop :=
  ∀ id f, p id = some f → fs id = some f.signature ∧ f.valid fs = true

def Ready (fs : Signatures) (f : TypedFn) : List Cursor.Cursor → Prop
  | [] => True
  | .block stmts pc :: k =>
    checkBlock f.locals f.signature fs (stmts.drop pc) = true ∧ Ready fs f k
  | .loop h _ b _ :: k =>
    checkBlock f.locals f.signature fs h = true ∧
    checkBlock f.locals f.signature fs b = true ∧ Ready fs f k

inductive Chain (fs : Signatures) : TypedFn → Cursor.Link → List Cursor.Activation → Prop
  | root {f : TypedFn} {n : Nat} : Chain fs f ⟨n,none⟩ []
  | parent {f g : TypedFn} {s : Slots} {k : List Cursor.Cursor}
      {l : Cursor.Link} {rest : List Cursor.Activation} {d : Nat} {args : List TArg}
      (valid : g.valid fs = true) (typed : Typed g.locals s) (ready : Ready fs g k)
      (dest : g.locals[d]? = some f.signature.result)
      (inputs : args.mapM (TArg.infer g.locals) = some f.signature.params)
      (parent : Chain fs g l rest) :
      Chain fs f ⟨args.length,some ⟨d,Cursor.entries 0 args⟩⟩ (⟨s,k,l⟩ :: rest)

def Safe (fs : Signatures) : Cursor.Machine → Prop
  | .active _ (⟨s,k,l⟩ :: rest) =>
    ∃ f : TypedFn, f.valid fs = true ∧ Typed f.locals s ∧ Ready fs f k ∧ Chain fs f l rest
  | .active _ [] => False
  | .returned .. => True

variable {fs : Signatures} {f : TypedFn} {s : Slots} {k : List Cursor.Cursor}
    {l : Cursor.Link} {rest : List Cursor.Activation} {n : Nat}
    {y : Cursor.Machine} {v : Value}

theorem layout (valid : f.valid fs = true) :
    f.locals.take f.signature.params.length = f.signature.params.map Prod.snd :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp valid).1

theorem body (valid : f.valid fs = true) :
    Ready fs f [.block f.body 0] :=
  ⟨(Bool.and_eq_true_iff.mp valid).2,True.intro⟩

theorem first {vs : List Value} (valid : f.valid fs = true)
    (args : matched vs (f.signature.params.map Prod.snd)) : Safe fs (Cursor.start f vs) :=
  ⟨f,valid,extended (layout valid) args,body valid,.root⟩

theorem resumed (valid : f.valid fs = true) (typed : Typed f.locals s)
    (link : Chain fs f l rest) (fits : Fits v f.signature.result)
    (hit : Cursor.finish n s l rest v = some y) : Safe fs y := by
  cases link with
  | root =>
    cases Option.some.inj hit
    exact True.intro
  | parent ok parent ready dest inputs chain =>
    simp only [Cursor.finish,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at hit
    obtain ⟨post,roots,next,write,rfl⟩ := hit
    have before := restored parent inputs typed (layout valid) roots
    exact ⟨_,ok,written before dest fits write,ready,chain⟩

theorem called {p : Program} {d id : Nat} {args : List TArg} (checked : Checked p fs)
    (valid : f.valid fs = true) (typed : Typed f.locals s) (ready : Ready fs f k)
    (link : Chain fs f l rest) (decl : checkStmt f.locals f.signature fs (.call d id args) = true)
    (hit : Cursor.statement p n s k l rest (.call d id args) = some y) : Safe fs y := by
  simp only [Cursor.statement,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at hit
  obtain ⟨g,target,_,_,built,binding,_,_,_,_,rfl⟩ := hit
  obtain ⟨sig,child⟩ := checked _ _ target
  simp [checkStmt,sig] at decl
  obtain ⟨⟨⟨_,dest⟩,_⟩,inf⟩ := decl
  obtain ⟨params,slots,roots,size⟩ := Cursor.bound binding
  have fits := arguments typed inf (Frames.inputs params)
  simp only [Cursor.fresh,Safe,slots,roots,size]
  exact ⟨g,child,extended (layout child) fits,body child,
    .parent valid (waiting typed args) ready dest inf link⟩

end NativeProof.Frames.Raw
