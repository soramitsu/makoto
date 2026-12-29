import HostCellPostCountCall
import HostCellRunThreshold
import EchoLockReplay

/-! A callback cut consumes the last available step, with the same
    reached instruction as its nested control trace. A return uses
    precisely its own tick count to resume the suspended worker. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.PostCount
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open Worker (IOState)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

open EchoLock.Record (Shape Spans Word word recValue closureCode)
open Buffer (fuel callback)
open EchoLock (stats)
open EchoLock.Context (lift Unlock)

def entered (p : Schema.Program) (b : Raw.Budget) (req : EchoLock.Request) (old : EchoLock.V) :=
  Calls.enter p 13 (EchoLock.arguments req old) b (fuel b)

def Failed (p : Schema.Program) (b total : Raw.Budget) (parent : Config) (code : Raw.Block)
    (req : EchoLock.Request) (old : EchoLock.V) : Prop :=
  callback p b req old = .error .limit ∧
  ((b.depth = 1 ∧ entered p b req old = .rejected .limit 0 1 ∧
    (Raw.step Raw.machine p total {} (EchoLock.child parent code)).status =
      .abort (if b.steps = 0 then .steps else .depth)) ∨
   (2 ≤ b.depth ∧ b.steps < 26 ∧ ∃ xs z,
    Raw.run Raw.machine p total (EchoLock.child parent code) xs = (.running,z) ∧
    z.ticks = total.steps ∧ (Raw.step Raw.machine p total {} z).status = .abort .steps ∧
    entered p b req old = .rejected .limit (place Raw.machine z.live.stack) (b.steps+1)))

def Finished (p : Schema.Program) (b total : Raw.Budget) (parent : Config) (code : Raw.Block)
    (req : EchoLock.Request) (old new : EchoLock.V) : Prop :=
  callback p b req old = .ok (new,Raw.Full.unit) ∧ StatsRefinement.Valid p 2 new ∧
  2 ≤ b.depth ∧ ∃ o, EchoLock.Evidence p b (fuel b) req old new Raw.Full.unit o ∧
    parent.ticks + o.state.ticks ≤ total.steps ∧
    Unlock Raw.machine p total (EchoLock.child parent code)
      (EchoLock.Context.resume parent o.state.ticks) o.choices

variable {p : Schema.Program} {b total : Raw.Budget} {parent : Config} {code : Raw.Block}
    {req : EchoLock.Request} {old new : EchoLock.V}
    {f g : Func} {fp gp : Spans} {r s x y : Int}

theorem cut (budget : EchoLock.Context.budget parent b = total)
    (depth : 2 ≤ b.depth) (bound : b.steps < 26) {xs : List Raw.Advice}
    (short : Cut Raw.machine p b (start code) xs (entered p b req old) .limit) :
    Failed p b total parent code req old := by
  obtain ⟨before,rest,z,path,ran,full,stop⟩ := short
  have used : z.ticks = b.steps := by
    have upper := Raw.runBound (by exact Nat.zero_le _) ran
    have lower : b.steps ≤ z.ticks := by
      unfold spent at full
      split at full <;> try contradiction
      all_goals simp only [Bool.and_eq_true,decide_eq_true_eq] at full <;>
        first | contradiction | exact full | exact full.2
    exact Nat.le_antisymm upper lower
  have fail : (Raw.step Raw.machine p b {} z).status = .abort .steps :=
    (exhausted rfl).mp full
  subst total
  refine ⟨?_,.inr ⟨depth,bound,before,lift parent z,running ran parent,?_,?_,?_⟩⟩
  · unfold entered at stop
    rw [callback,stop]
  · change parent.ticks + z.ticks = parent.ticks + b.steps
    rw [used]
  · rw [EchoLock.Context.step]
    simp only [EchoLock.Context.event,fail]
  · rw [used] at stop
    exact stop

theorem shallow (budget : EchoLock.Context.budget parent b = total)
    (shape : Shape p f g fp gp)
    (got : req.got = word x) (put : req.put = word y)
    (hr : Word r) (hs : Word s) (hx : Word x) (hy : Word y)
    (depth : b.depth = 1) :
    Failed p b total parent (closureCode fp) req (stats r s) := by
  have stop : entered p b req (stats r s) = .rejected .limit 0 1 := by
    rw [entered,EchoLock.arguments,got,put]
    exact Buffer.rejected shape hr hs hx hy depth
  refine ⟨?_,.inl ⟨depth,stop,?_⟩⟩
  · unfold entered at stop
    rw [callback,stop]
  · subst total
    change (Raw.step Raw.machine p (EchoLock.Context.budget parent b) {}
      (lift parent (start (closureCode fp)))).status = _
    rw [EchoLock.Context.step]
    have plan : Raw.plan p {} ⟨EchoLock.Record.callKind,0,fp 0⟩ =
        .call 16 false false (EchoLock.Record.code gp) := by
      simp [Raw.plan,EchoLock.Record.callKind,Raw.invoke,shape.helper,shape.helperCode]
    simp only [start,Raw.start,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,closureCode,
      List.getElem?_cons_zero,Option.map_some,Raw.fetch,Bool.and_false,Bool.false_eq_true,
      if_false,plan,Raw.act,List.length_nil,depth]
    split
    · rw [if_pos (by omega : b.steps = 0)]; rfl
    · rw [if_neg (by omega : b.steps ≠ 0)]; rfl

theorem finished (budget : EchoLock.Context.budget parent b = total)
    (depth : 2 ≤ b.depth) (called : Raw.beginAt Raw.machine p 13 = some (start code))
    (checked : EchoLock.program p = true) (valid : EchoLock.statsValue old = true)
    (ok : StatsRefinement.Valid p 2 new)
    (done : EchoLock.run p b (fuel b) req old = .ok (new,Raw.Full.unit)) :
    Finished p b total parent code req old new := by
  obtain ⟨o,evidence⟩ := EchoLock.evidence checked (EchoLock.statsFree valid) done
  obtain ⟨f,c,s,⟨_,_,entry,_,_⟩,did⟩ := Calls.opened evidence.execution
  rw [called] at entry
  cases entry
  subst total
  refine ⟨?_,ok,depth,o,evidence,?_,EchoLock.Context.replay parent did⟩
  · simp only [callback,evidence.execution,evidence.exclusive,← evidence.result]
  · obtain ⟨_,_,_,_,⟨_,_,first,_,_⟩,correct,_⟩ := evidence.verified
    rw [called] at first
    cases first
    have within := Raw.returnedBound (by exact Nat.zero_le _) correct.2.1
    exact Nat.add_le_add_left within _

#print axioms cut
#print axioms shallow
#print axioms finished
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.PostCount
