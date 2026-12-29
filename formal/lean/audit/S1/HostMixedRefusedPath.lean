import HostMixedAnalyzed

/-! A checked switch records the complete refused branch. Recover
    the exact Core return and, in the second branch, the prior drop. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

namespace Startup.Offset
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Tasks.Transport (Agrees action)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {b : Raw.Budget}
    {q u : Mutex.Start} {k n : Nat} {o : Heap.Oracle} {m d : Mutex.Machine}
    {a : HostBox.Request emptyObs} {s : Clock.Setup} {worker : Raw.Budget}

namespace Answers
variable {r : Mutex.Table} {o u : Heap.Oracle} {i tag : Nat} {w : Wrap}
    {start x z : PoolState emptyObs} {rest : Mutex.Machine}

section
variable {kind : Tasks.Kind} {stmt : Stmt} {body : List Stmt}

def refusedBody (drop ret : Span) : Tasks.Kind → List Stmt
  | .mutex => [⟨.Return (some (.Const (.Int "2" .U8))),16,ret⟩]
  | .atomic => [⟨.Drop ⟨12,[]⟩,22,drop⟩,⟨.Return (some (.Const (.Int "2" .U8))),23,ret⟩]

theorem refusalShape (hit : EchoShared.instruction stmt = some (switchOp kind)) (p : Schema.Program) :
    ∃ drop ret, Raw.plan p (pick false) stmt = .enter (refusedBody drop ret kind) := by
  unfold EchoShared.instruction at hit
  split at hit <;> try (cases kind <;> simp [switchOp] at hit <;> done)
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Prod.exists,
    Option.pure_def,Option.some.injEq] at hit
  obtain ⟨_,_,r,which,status,how,op⟩ := hit
  unfold EchoShared.denial at how
  split at how <;> try contradiction
  · rename_i zz rr retSpan
    cases how
    cases kind <;> simp [switchOp] at op
    · obtain ⟨_,_,_,_,_,rfl,rfl⟩ := op
      exact ⟨retSpan,retSpan,rfl⟩
  · rename_i index dd dropSpan zz rr retSpan
    cases how
    cases kind <;> simp [switchOp] at op
    obtain ⟨_,_,_,_,_,rfl,⟨rfl,rfl⟩,rfl⟩ := op
    exact ⟨dropSpan,retSpan,rfl⟩

#print axioms refusalShape
end

/-! Execute the second arm of the same source switch. The raw
    return closes the parent frame in two ticks for a mutex, or three
    for an atomic registration, including its cleanup. -/

section
variable {kind : Tasks.Kind} {stmt : Stmt} {t : Raw.Config Raw.Window}
    {here after : Raw.Window} {tail : Raw.Spine Raw.Window}

def stopAt (p : Schema.Program) (b : Raw.Budget) (ctrl : Raw.Config Raw.Window)
    (kind : Tasks.Kind) : Option (Raw.Config Raw.Window) := do
  let first := Raw.step Raw.machine p b {} ctrl
  let done ← match kind with
    | .mutex => some first
    | .atomic => do
      guard (first.status == .running)
      pure (Raw.step Raw.machine p b {} first.state)
  guard (done.status == .returned)
  return done.state

theorem stopped (stack : t.live.stack = .block here :: tail)
    (read : Raw.machine.fetch here = some (stmt,after))
    (hit : EchoShared.instruction stmt = some (switchOp kind))
    (base : t.saved = []) (room : t.ticks + 3 ≤ b.steps) (p : Schema.Program) :
    let first := Raw.step Raw.machine p b (pick false) t
    first.status = .running ∧
      ∃ final, stopAt p b first.state kind = some final ∧ final.ticks ≤ b.steps := by
  obtain ⟨drop,ret,plan⟩ := refusalShape hit p
  have no : (pick false).moreTasks = false := rfl
  have one : ¬ t.ticks + 1 > b.steps := by omega
  have two : ¬ t.ticks + 1 + 1 > b.steps := by omega
  have three : ¬ t.ticks + 1 + 1 + 1 > b.steps := by omega
  dsimp only
  simp only [Raw.step,stack,Raw.dispatch,read,Raw.fetch,no,Bool.and_false,
    Bool.false_eq_true,if_false,plan,one,Raw.act,Raw.moving,Raw.Config.set]
  cases kind <;>
    simp [stopAt,Raw.step,Raw.dispatch,Raw.fetch,Raw.machine,Raw.advance,Raw.plan,
      Raw.act,Raw.atom,refusedBody,two,three,base,guard] <;> omega

#print axioms stopped
end

/-! Recover the refusal execution from a successful source
    option check. Only the rights frame changes with the answer. -/

section
variable {kind : Tasks.Kind} {t : Raw.Config Raw.Window}
    {aux : Makoto.S1.Frame} {budget : Raw.Budget} {dest : Mutex.Start}

theorem otherArm (ok : CellStep.advance p b q (switchOp kind) (pick true) = some t)
    (room : q.ctrl.ticks + 3 ≤ b.steps) (aux : Makoto.S1.Frame) :
    ∃ c, unwrapPath p b {q with aux := aux} kind false = some c ∧ c.ticks ≤ b.steps := by
  simp only [CellStep.advance,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨f,slot,_,decl,_,frame,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i here tail stack
  simp only [Prod.exists,Calls.guarded,Option.pure_def,Option.some.injEq,
    Option.bind_eq_some_iff] at ok
  obtain ⟨stmt,after,read,_,matched,_⟩ := ok
  have hit : EchoShared.instruction stmt = some (switchOp kind) :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp matched).1
  have base : q.ctrl.saved = [] := by
    simp only [Bool.and_eq_true,List.isEmpty_iff] at frame
    exact frame.1.1.1.1.1.1.1.2
  obtain ⟨running,c,done,paid⟩ := stopped stack read hit base room p
  have step : CellStep.advance p b {q with aux := aux} (switchOp kind) (pick false) =
      some (Raw.step Raw.machine p b (pick false) q.ctrl).state := by
    change CellStep.advance p b q (switchOp kind) (pick false) = _
    simp only [CellStep.advance,slot,decl,frame,stack,read,matched,running,guard,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def,if_true,beq_self_eq_true]
  refine ⟨c,?_,paid⟩
  simp only [unwrapPath,step,Option.bind_eq_bind,Option.bind_some,Bool.false_eq_true,if_false]
  exact done

theorem optionFacts (ok : unwrap p b q kind = some (dest,none)) :
    (∃ c, unwrapPath p b q kind true = some c) ∧
    hole q (optionSlot kind+2) = true ∧ hole q (optionSlot kind+1) = true ∧
    hole q (optionSlot kind+3) = true := by
  simp only [unwrap,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def] at ok
  obtain ⟨_,_,_,_,_,ok⟩ := ok
  split at ok
  case isFalse =>
    cases kind <;> simp [Option.bind_eq_some_iff] at ok
  simp only [Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at ok
  obtain ⟨_,⟨⟨one,two⟩,three⟩,_,_,_,_,_,_,c,path,_⟩ := ok
  exact ⟨⟨c,path⟩,one,two,three⟩

theorem flipPath (ok : unwrap p b q kind = some (dest,none))
    (le : b.steps ≤ budget.steps) (dep : b.depth = budget.depth)
    (room : q.ctrl.ticks + 3 ≤ budget.steps) (aux : Makoto.S1.Frame) :
    ∃ c, unwrapPath p budget {q with aux := aux} kind false = some c ∧ c.ticks ≤ budget.steps := by
  obtain ⟨_,path⟩ := (optionFacts ok).1
  simp only [unwrapPath,Option.bind_eq_bind,Option.bind_eq_some_iff] at path
  obtain ⟨_,step,_⟩ := path
  exact otherArm (Clock.laterAdvance step le dep) room aux

#print axioms otherArm
#print axioms optionFacts
#print axioms flipPath
end

end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
