import HostParentReturn

/-! A successful subcall, its checked return to the caller and any
    successful continuation compose without replaying a host request. -/
namespace Makoto.S1.HostLive.Machine.Nest
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev AnswerOf (C : Type) (obs : Obs) := Raw.Full.Answer C (Memory obs) Raw.Full.Value

variable {obs : Obs} {p : Schema.Program} {f g : Func} {s : Memory obs} {C : Type}
  {cur : Raw.Cursor C} {c u : Raw.Config C} {b : Raw.Budget} {n extra : Nat}
  {a : Parent} {z : Calls.State} {out rest : AnswerOf C obs}

def delivery (p : Schema.Program) (a : Parent) (out : AnswerOf C obs) (z : Calls.State) : Prop :=
  Calls.answer p (Calls.Nest.join a out.memory.calls)
    out.memory.calls.live.store out.value = .ok {data := z} ∧ Calls.shape p z = true

def resume (out : AnswerOf C obs) (z : Calls.State) : Memory obs :=
  {out.memory with calls := z}

theorem replay (valid : Calls.Nest.Valid p a)
    (ran : drive cur (engine obs) p f b n c s = .success out)
    (deliver : delivery p a out z)
    (done : drive cur (engine obs) p g (Raw.Nesting.budget u b) extra
      (Raw.Nesting.resume u out.state.ticks) (resume out z) = .success rest) :
    ∃ history, drive cur (engine obs) p g (Raw.Nesting.budget u b) (out.choices.length + extra)
      (Raw.Nesting.lift false u c) (lift a s) =
        .success {rest with choices := out.choices ++ rest.choices,history := history ++ rest.history} := by
  induction n generalizing c s out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ran
    dsimp only at ran
    split at ran <;> try contradiction
    rename_i free
    split at ran <;> try contradiction
    rename_i d did
    split at ran <;> try contradiction
    rename_i shape
    have stack : (Raw.Nesting.lift false u c).live.stack = c.live.stack := rfl
    have eff := effect (g := g) a did
    have ok : (engine obs).shape p g (lift a d.data) = true :=
      Calls.Nest.shaped a valid shape
    split at ran <;> try contradiction
    · rename_i status result
      cases next : drive cur (engine obs) p f b n (Raw.step cur p b d.advice c).state d.data with
      | rejected => rw [next] at ran; contradiction
      | success q =>
        rw [next] at ran
        cases ran
        obtain ⟨ds,later⟩ := ih next deliver done
        refine ⟨lift a d.data::ds,?_⟩
        rw [mapped,result] at eff
        simp only [List.length_cons,Nat.succ_add,List.cons_append,drive,spent,free,Bool.false_eq_true,ite_false,stack,eff,
          extended,ok,ite_true,Raw.Nesting.step,Raw.Nesting.event,status,result,later]
        rfl
    · rename_i value status result
      split at ran <;> try contradiction
      cases ran
      have plain := advice did result
      obtain ⟨give,final⟩ := deliver
      have sent : Calls.answer p (Calls.Nest.join a d.data.calls) d.data.calls.live.store value =
          .ok {data := z} := give
      simp only [mapped,result,sent] at eff
      have fit : (engine obs).shape p g {d.data with calls := z} = true := final
      rw [plain] at status
      simp only [resume,plain] at done
      refine ⟨[{d.data with calls := z}],?_⟩
      simp only [List.length_cons,Nat.succ_add,List.length_nil,Nat.zero_add,List.cons_append,
        List.nil_append,drive,spent,free,ite_false,stack,eff,ordinary,fit,ite_true,Raw.Nesting.step,
        Raw.Nesting.event,status,Bool.false_eq_true,done,plain]
      rfl

end Makoto.S1.HostLive.Machine.Nest
