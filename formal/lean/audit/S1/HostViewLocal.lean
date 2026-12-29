import HostNestedLent
import HostFlowConsole

/-! Branch and console steps in a nested activation with arbitrary
    shared views. Both keep the original view list, caller stack and
    host world. An attempted write to a protected slot is invalid. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Nested
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f entry : Func} {args : List Full.Value}
  {j i site n : Nat} {xs : List Arg} {sp : Schema.Span} {code : Block}
  {saved : List (Raw.Frame Window)} {outer : List Calls.Act} {dst : Option Nat} {room : Nat}
  {R : Store → Prop} {s : Store} {x : Window} {spine : Raw.Spine Window}
  {b : Raw.Budget} {input : Calls.Oracle} {obs : Machine.Obs} {w : Effects.World}

theorem branchLent {cond : Schema.Operand} {yes no : Block}
    (idx : p.fns[i]? = some f) (quiet : Goal.stays cond = true)
    (s : Store) (outer : List Calls.Act) (dst : Option Nat) (room : Nat) (input : Calls.Oracle) (views : List Nat)
    (w : Effects.World) (rs : Machine.Tape obs) :
    Machine.perform p ⟨lent outer dst room input i s views [],w,rs⟩ (.If cond yes no) = .error .invalid ∨
      ∃ v : Bool, Full.readOperand s cond = some (Full.bit v,s) ∧
        Machine.perform p ⟨lent outer dst room input i s views [],w,rs⟩ (.If cond yes no) =
          .ok {data := ⟨lent outer dst room input i s views [],w,rs⟩,advice := {condition := v}} := by
  have noMoves : Calls.moved cond = [] := by cases cond <;> first | rfl | contradiction
  simp only [Machine.perform,Machine.marked,Bool.false_eq_true,ite_false,Calls.perform,
    lent,idx,Calls.touched,noMoves,Calls.inside,Full.perform,Full.branch]
  cases read : Full.readOperand s cond with
  | none => exact .inl rfl
  | some pair =>
    obtain ⟨⟨k,children⟩,t⟩ := pair
    have same := @Goal.stayed (Goal.meaning p id) _ _ _ _ quiet read
    subst t
    cases k <;> try exact .inl rfl
    cases children <;> first | exact .inl rfl | exact .inr ⟨_,rfl,rfl⟩

theorem consoleLent [Meaning] {views : List Nat} (idx : p.fns[i]? = some f)
    (rest : machine.rest x = ⟨.Call none (.Fn j) xs [],site,sp⟩::code)
    (kind : consoleSite p j xs = true)
    (left : Wrapper.Pending p f args (machine.rest x) s R)
    (fresh : spent machine b (pos saved i x n spine) = false) (rs : Machine.Tape obs)
    {Q : Machine.Goal Window} {I : Continue Window}
    (resume : ∀ y t, machine.rest y = code → Wrapper.Pending p f args code t R →
      I (pos saved i y (n+1) spine) (lent outer dst room input i t views []) w) :
    localGoal p b Q I (pos saved i x n spine)
      (effectAt machine (Machine.engine obs) p entry ⟨lent outer dst room input i s views [],w,rs⟩
        (pos saved i x n spine).live.stack) := by
  obtain ⟨y,found,after⟩ := unroll rest
  obtain ⟨out,print⟩ := Option.isSome_iff_exists.mp kind
  obtain ⟨g,fn,printed⟩ := Option.bind_eq_some_iff.mp print
  obtain ⟨body,native⟩ := Calls.outputBody printed
  have unmarked : Machine.marked p (.Call none (.Fn j) xs []) = false := by
    simp only [Machine.marked,fn,Option.bind_some]
    split <;> try rfl
    rename_i op host
    unfold Calls.output at printed
    split at printed <;> try contradiction
    simp [host] at printed
  have enough : ¬ n+1 > b.steps := by have := time found fresh; omega
  have ctrl : (Raw.step machine p b {} (pos saved i x n spine)).state =
      pos saved i y (n+1) spine := by
    simp [pos,Raw.step,Raw.dispatch,found,Raw.fetch,enough,Raw.plan,Raw.invoke,
      Raw.locking,fn,body,Raw.act]
  by_cases writable : ((Calls.touched (.Call none (.Fn j) xs [])).all fun l =>
      !views.contains l) = true
  case neg =>
    simp only [show (pos saved i x n spine).live.stack = .block x :: spine from rfl,
      effectAt,found,Machine.engine,Machine.perform,unmarked,Bool.false_eq_true,
      ite_false,Calls.perform,lent,idx,must,require,writable,Bind.bind,Except.bind]
    exact fun named => named.1 rfl
  simp only [show (pos saved i x n spine).live.stack = .block x :: spine from rfl,
    effectAt,found,Machine.engine,Machine.perform,unmarked,Bool.false_eq_true,
    ite_false,Calls.perform,lent,idx,must,require,writable,ite_true,
    Bind.bind,Except.bind,Calls.reach,fn,native,printed,Calls.emit]
  cases event : out.event s with
  | none => exact fun named => named.1 rfl
  | some e =>
    rw [rest] at left
    change I (Raw.step machine p b {} (pos saved i x n spine)).state
      (lent outer dst room input i s views []) w
    rw [ctrl]
    exact resume y s after (consoleJoin kind left)

#print axioms branchLent
#print axioms consoleLent
end Makoto.S1.HostLive.StaticFlow.Sequence.Nested
