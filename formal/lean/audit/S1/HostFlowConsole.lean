import HostFlowLocal

/-! A checked void console call acts on the current store. Its event must
    exist to advance, but no host reply, ownership, or world is consumed.
    The symbolic state after the call is the one before it. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f g : Func} {args : List Full.Value}
  {j i site n : Nat} {xs : List Arg} {sp : Schema.Span} {code : Block}
  {R : Store → Prop} {s : Store} {x : Window} {spine : Raw.Spine Window}
  {b : Raw.Budget} {input : Calls.Oracle} {obs : Machine.Obs} {w : Effects.World}

def consoleSite (p : Schema.Program) (j : Nat) (xs : List Arg) : Bool :=
  (Calls.printSite p none j xs []).isSome

private theorem same {entry : List (Option Term)} {m : Nat} {vers : List Nat}
    {σ : Sym} {o : Goal.Out} {out : Calls.Output}
    (fn : p.fns[j]? = some g) (print : Calls.printSite p none j xs [] = some out)
    (step : HostQuestions.stmt p f entry none
      ⟨.Call none (.Fn j) xs [],site,sp⟩ m vers σ = some o) : o.next = some σ := by
  rw [HostQuestions.stmt] at step
  split at step <;> try contradiction
  simp only [HostQuestions.action,HostQuestions.dispatch,fn,Option.bind_eq_bind,
    Option.bind_some] at step
  simp only [HostQuestions.console,fn,Option.bind_eq_bind,Option.bind_some] at step
  split at step
  · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at step
    obtain ⟨_,_,_,_,rfl⟩ := step
    rfl
  · rw [Goal.action,print] at step
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at step
    obtain ⟨_,_,next⟩ := step
    cases out <;> simp [Option.bind_eq_some_iff] at next
    · obtain ⟨_,rfl⟩ := next
      rfl
    · obtain ⟨_,_,_,_,rfl⟩ := next
      rfl

theorem consoleJoin [Meaning] (kind : consoleSite p j xs = true)
    (left : Wrapper.Pending p f args (⟨.Call none (.Fn j) xs [],site,sp⟩::code) s R) :
    Wrapper.Pending p f args code s R := by
  obtain ⟨out,print⟩ := Option.isSome_iff_exists.mp kind
  obtain ⟨_,fn,_⟩ := Option.bind_eq_some_iff.mp print
  obtain ⟨_,_,_,_,_,_,_,step,_,model,_,done⟩ := left.headStep
  exact done _ (same fn print step) _ _ Agree.refl model

private theorem projected {out : Calls.Output} (idx : p.fns[i]? = some f)
    (fn : p.fns[j]? = some g) (printed : Calls.output g none xs [] = some out)
    (s : Store) (b : Raw.Budget) (input : Calls.Oracle) (w : Effects.World) (rs : Machine.Tape obs) :
    let m : Machine.Memory obs := ⟨Calls.boot f i s b input,w,rs⟩
    Machine.perform p m (.Call none (.Fn j) xs []) = .error .invalid ∨
    ∃ event, out.event s = some event ∧
      Machine.perform p m (.Call none (.Fn j) xs []) = .ok {data := m} := by
  have unmarked : Machine.marked p (.Call none (.Fn j) xs []) = false := by
    simp only [Machine.marked,fn,Option.bind_some]
    split <;> try rfl
    rename_i op host
    unfold Calls.output at printed
    split at printed <;> try contradiction
    simp [host] at printed
  have native := (Calls.outputBody printed).2
  simp only [Machine.perform,unmarked,Bool.false_eq_true,ite_false,Calls.perform,
    Calls.boot,idx,must,require]
  split
  · simp only [Bind.bind,Except.bind,Calls.reach,fn,must,native,printed,Calls.emit]
    cases event : out.event s with
    | some e => exact .inr ⟨e,rfl,rfl⟩
    | none => exact .inl rfl
  · exact .inl rfl

theorem consoleStep [Meaning] (idx : p.fns[i]? = some f)
    (rest : machine.rest x = ⟨.Call none (.Fn j) xs [],site,sp⟩::code)
    (kind : consoleSite p j xs = true)
    (left : Wrapper.Pending p f args (machine.rest x) s R)
    (fresh : spent machine b (pos i x n spine) = false) (rs : Machine.Tape obs)
    {Q : Machine.Goal Window} {I : Continue Window}
    (resume : ∀ y t, machine.rest y = code → Wrapper.Pending p f args code t R →
      I (pos i y (n+1) spine) (Calls.boot f i t b input) w) :
    localGoal p b Q I (pos i x n spine)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
        (pos i x n spine).live.stack) := by
  obtain ⟨y,found,after⟩ := unroll rest
  obtain ⟨_,print⟩ := Option.isSome_iff_exists.mp kind
  obtain ⟨g,fn,printed⟩ := Option.bind_eq_some_iff.mp print
  have body := (Calls.outputBody printed).1
  simp only [show (pos i x n spine).live.stack = .block x :: spine from rfl,
    effectAt,found,Machine.engine]
  rcases projected idx fn printed s b input w rs with bad | ⟨_,_,run⟩
  · rw [bad]
    exact fun named => named.1 rfl
  have enough : ¬ n+1 > b.steps := by have := time found fresh; omega
  have ctrl : (Raw.step machine p b {} (pos i x n spine)).state = pos i y (n+1) spine := by
    simp [pos,Raw.step,Raw.dispatch,found,Raw.fetch,enough,Raw.plan,Raw.invoke,
      Raw.locking,fn,body,Raw.act]
  rw [run]
  simp only [localGoal,ctrl]
  rw [rest] at left
  exact resume y s after (consoleJoin kind left)

#print axioms consoleJoin
#print axioms consoleStep
end Makoto.S1.HostLive.StaticFlow.Sequence
