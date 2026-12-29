import HostCellPostCountResult

/-! Every initial allowance has an outcome from the reached lock.
    Deeper budgets may execute the callback, with enough time to
    publish both saturated counts and return to the worker. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.PostCount
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open Worker (IOState)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

open EchoLock.Record (Shape Spans Word word recValue closureCode)
open Buffer (up fuel)
open EchoLock (stats)

variable {p : Schema.Program} {b total : Raw.Budget} {w q : Start} {sent : Nat}
    {body : EchoStart.Body} {r s : Int}

theorem numbers (h : Ready p body w sent q) :
    Word (Positive.used w) ∧ Word sent := by
  obtain ⟨_,_,captured⟩ := h.captured
  obtain ⟨x,y,left,right,hx,hy⟩ := EchoLock.Record.numbers captured
  simp only [request,EchoLock.Record.word,number,Raw.Full.Value.node.injEq,Raw.Full.Kind.number.injEq,
    and_true] at left right
  subst x y
  exact ⟨hx,hy⟩

def Result (p : Schema.Program) (w : Start) (sent : Nat) (q : Start) (body : EchoStart.Body)
    (total : Raw.Budget) (r s : Int) : Prop :=
  let parent := (up q body).ctrl
  let b := allowance total q
  let req := request w sent
  let old := stats r s
  let new := recValue r s (Positive.used w) sent
  let here := Raw.step Raw.machine p total {} q.ctrl
  if total.steps ≤ q.ctrl.ticks then here.status = .abort .steps
  else if total.depth ≤ q.ctrl.saved.length + 1 then here.status = .abort .depth
  else EchoLock.Context.budget parent b = total ∧
    ∃ code, Raw.beginAt Raw.machine p 13 = some (start code) ∧
      here = ⟨.call,.running,EchoLock.child parent code⟩ ∧
      (Failed p b total parent code req old ∨ Finished p b total parent code req old new)

theorem dispatch (h : Ready p body w sent q) (valid : EchoLock.statsValue (stats r s) = true)
    (total : Raw.Budget) :
    Result p w sent q body total r s := by
  unfold Result
  dsimp only
  split
  · exact spentLock h (by assumption)
  rename_i space
  have room := Nat.lt_of_not_ge space
  split
  · exact shallowLock h room (by assumption)
  rename_i below
  have depth := Nat.lt_of_not_ge below
  let b := allowance total q
  have budget := remaining room depth body
  have current : 0 < b.depth := by simp only [b,allowance]; omega
  obtain ⟨stmt,site,captured⟩ := h.captured
  obtain ⟨code,called,acquire⟩ := EchoLock.acquire captured h.top site room depth
  obtain ⟨f,g,fp,gp,shape⟩ := EchoLock.Record.structural h.recognized
  have actual : Raw.beginAt Raw.machine p 13 = some (start (closureCode fp)) := by
    simp [Raw.beginAt,shape.root,shape.rootCode,start]
  have eq := Option.some.inj (called.symm.trans actual)
  cases eq
  obtain ⟨hx,hy⟩ := numbers h
  obtain ⟨⟨hr,hs⟩,_⟩ := by simpa only [EchoLock.statsValue,stats,number,Bool.and_eq_true]
    using valid
  refine ⟨budget,_,actual,acquire,?_⟩
  by_cases deep : 2 ≤ b.depth
  · rcases constrained shape hr hs hx hy deep with ⟨o,ran,value,slot⟩|⟨short,o,_,failure⟩
    · apply Or.inr
      apply finished budget deep actual (EchoLock.captured captured).1 valid
        (EchoLock.Record.updated shape.stats hr hs hx hy)
      change EchoLock.run p b (fuel b) (request w sent) (stats r s) = _
      have ran' : Calls.enter p 13 (EchoLock.arguments (request w sent) (stats r s))
          b (fuel b) = .success o := ran
      simp only [EchoLock.run,ran',slot,value]
    · exact .inl (cut budget deep short failure)
  · have one : b.depth = 1 := by omega
    exact .inl (shallow budget shape rfl rfl hr hs hx hy one)

theorem succeeds (h : Ready p body w sent q) (valid : EchoLock.statsValue (stats r s) = true)
    (space : q.ctrl.ticks + 27 ≤ total.steps)
    (depth : q.ctrl.saved.length + 3 ≤ total.depth) :
    let parent := (up q body).ctrl
    let b := allowance total q
    ∃ code, Raw.step Raw.machine p total {} q.ctrl =
      ⟨.call,.running,EchoLock.child parent code⟩ ∧
      Finished p b total parent code (request w sent) (stats r s)
        (recValue r s (Positive.used w) sent) := by
  have result := dispatch h valid total
  simp only [Result,show ¬total.steps ≤ q.ctrl.ticks by omega,
    show ¬total.depth ≤ q.ctrl.saved.length + 1 by omega,if_false] at result
  obtain ⟨_,code,_,entered,fail|done⟩ := result
  · rcases fail.2 with ⟨one,_⟩|⟨_,short,_⟩
    · simp only [allowance] at one; omega
    · simp only [allowance] at short; omega
  · exact ⟨_,entered,done⟩

#print axioms numbers
#print axioms dispatch
#print axioms succeeds
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.PostCount
