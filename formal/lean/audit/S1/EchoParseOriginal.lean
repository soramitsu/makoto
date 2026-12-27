import EchoParseRun
import DataGoalExtend
import DataCallExtend

/-! The full program's own goals suffice for the full program's return
    statement. The projection only serves as a proof step. -/
namespace Makoto.S1.Raw.Full.Goal.EchoParse
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Program} {i : Nat} {f : Func} {xs : List Int}

theorem ready (check : enabled p i f = true) :
    ∃ code gs, f.body = some code ∧ goals p f = some gs := by
  simp only [enabled,Bool.and_eq_true] at check
  obtain ⟨⟨⟨⟨ok,_⟩,_⟩,_⟩,same⟩ := check
  have someBody : f.body.isSome = true := by
    unfold recognized at ok
    split at ok <;> try contradiction
    simp only [Bool.and_eq_true] at ok
    exact ok.1.1.1.1.1.1.1.1.1.2
  obtain ⟨code,body⟩ := Option.isSome_iff_exists.mp someBody
  cases gen : goals p f with
  | none =>
    unfold sameGoals at same
    rw [gen] at same
    contradiction
  | some gs => exact ⟨code,gs,body,rfl⟩

theorem projectedValid [Meaning] {gs : List Obligation} (valid : ∀ o ∈ gs, o.Valid p) :
    ∀ o ∈ gs, o.Valid (project p i f) :=
  fun o mem => (Obligation.withTypes (p := p) (q := project p i f) rfl o).mp (valid o mem)

/-- A sufficiently funded invocation in the original program returns the
    port number required by the released predicate, or none for an invalid
    port. Every obligation is interpreted in the original program. -/
theorem totalOriginal [m : Meaning] {gs : List Obligation} {code : Block}
    (atSlot : p.fns[i]? = some f) (body : f.body = some code) (check : enabled p i f = true)
    (exactModel : EchoModel.Exact m) (gen : goals p f = some gs) (valid : ∀ o ∈ gs, o.Valid p)
    (bytes : Bytes xs) (size : xs.length < 2^64) (stream : Calls.Oracle := Calls.noInput) :
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine i code,[],0⟩ : Config Window) < fuel →
        ∃ out o, Calls.enter p i [input xs] b fuel stream = .success out ∧
          out.value = output o ∧ Makoto.S1.WindowsValues.returned xs o ∧
          (∀ n, o = some n → Data.inRange .U16 n = true) ∧
          Promises p f [input xs] out.memory.live.store out.value ∧
          Calls.Ensures p i [input xs] b fuel out stream := by
  obtain ⟨depth,steps,runs⟩ := total atSlot body check exactModel
    (generated check gen) (projectedValid valid) bytes size stream
  refine ⟨depth,steps,fun b deep long fuel enough => ?_⟩
  obtain ⟨out,o,done,val,good,range,_⟩ := runs b deep long fuel enough
  have run := Calls.Extend.enter (Calls.Extend.project atSlot) done
  have ok : recognized f = true := by
    simp only [enabled,Bool.and_eq_true] at check
    exact check.1.1.1.1
  refine ⟨out,o,run,val,good,range,?_,Calls.ensured run⟩
  rw [val]
  exact (promises_iff exactModel ok bytes _ _).mpr good

end Makoto.S1.Raw.Full.Goal.EchoParse
