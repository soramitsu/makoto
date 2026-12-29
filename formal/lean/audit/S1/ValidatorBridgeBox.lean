import ValidatorBridgeDiscard
import DataBoxOracleStep

/-! A refused allocation retires the actual argument's nested owners
    without discarding a linear record. The refusal branch consumes
    no storage name, even when the initial stock is empty. -/
namespace Makoto.S1.ValidatorBridge.Linearity
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Raw.Full Raw.Full.Static

variable {p : Program} {f : Func} {i l : Nat} {o : Operand}
    {st z : St} {t : Ty} {s : BoxOracle.State} {oracle : Heap.Oracle}

theorem boxInput (ok : BoxOracle.inputType p f i = some t) :
    ∃ g, p.fns[i]? = some g ∧ payload g = some t ∧ admits p g = true := by
  simp only [BoxOracle.inputType,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨g,atI,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i q params
  split at ok <;> try contradiction
  rename_i d locals
  simp only [Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,⟨op,_,_,_,mode,_,_,_,ret,_,_,decl,no⟩,rfl⟩ := ok
  have body := Calls.opBody op
  have tag : g.intrinsic = some (.Heap .BoxTryNew) := by
    unfold Calls.opOf at op
    split at op <;> try contradiction
    cases op
    assumption
  have shape : payload g = some d.ty := by
    simp [payload,body,tag,params,locals,mode,ret]
  have bound := (Calls.declaredParts decl).2.1.2
  rw [ret] at bound
  have small : bounded p 62 d.ty = true := bound
  refine ⟨g,atI,shape,(admits_iff shape).mpr ?_⟩
  exact fun yes => Bool.false_ne_true (no.symm.trans (staticComplete 2 small yes))

theorem refusal (models : Models p f st s.store)
    (ok : BoxOracle.check p f st l i o = some z) (denied : oracle s.next = false) :
    ∃ u x t, BoxOracle.perform oracle p f s (.Call (some l) (.Fn i) [.Value o] []) =
      .ok {data := u} ∧ Models p f z u.store ∧ readOperand s.store o = some (x,t) ∧
      x.every (unmarked p) = true ∧ u.next = s.next+1 ∧ u.stock = s.stock ∧
      u.store.locals[l]? = some (.node .none []) ∧ u.store.retired = x.owners ++ s.store.retired := by
  simp only [BoxOracle.check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists] at ok
  obtain ⟨ty,declaration,_,mid,argument,_,rfl,binding⟩ := ok
  obtain ⟨_,_,shape,yes⟩ := boxInput declaration
  obtain ⟨x,t,read,typed,model⟩ := operandOk models argument
  obtain ⟨_,_,bound⟩ := Calls.delivered binding
  have same := (operandCount 0 read).2
  have moved : Models p f mid {t with retired := x.owners ++ t.retired} := retire model
  obtain ⟨w,slot,sent,_,after⟩ := entered' moved bound .none
  refine ⟨⟨w,s.next+1,s.stock⟩,x,t,?_,after,read,discarded shape yes typed,rfl,rfl,
    slotEq slot,?_⟩
  · simp [BoxOracle.perform,BoxOracle.select,declaration,require,BoxOracle.install,read,
      BoxOracle.draw,Heap.run,denied,BoxOracle.delivered.mpr sent,must]
    rfl
  · simp [(assignCount 0 sent).2,same]

#print axioms boxInput
#print axioms refusal
end Makoto.S1.ValidatorBridge.Linearity
