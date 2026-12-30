import HostMixedShutdownWorkerTerminalBranch

/-! Worker locals are erased on return to the pending caller. The
    scheduler can therefore check that continuation before learning
    which word the atomic action will return. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Terminal
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

open WorkerTurn (Mem Config)
variable {p : Schema.Program} {b : Raw.Budget} {e : Continuous.Counter}
    {g : Func} {code : Raw.Block} {sp : Nat → Span} {old y : Int}
    {s : Store} {m : Mutex.Machine}

private theorem written {v : Raw.Full.Value} {i : Nat}
    (free : EchoClose.Free s) (clear : v.owners = []) :
    EchoClose.Free (EchoCounter.put s i v) := by
  intro j x found
  by_cases h : i = j
  · subst j
    have lt := (List.getElem?_eq_some_iff.mp found).choose
    simp only [EchoCounter.put,List.length_set] at lt
    simp [EchoCounter.put,lt] at found
    subst x
    exact clear
  exact free j _ (by simpa [EchoCounter.put,h] using found)

private theorem unseen (free : EchoClose.Free s) : Calls.seen [] 0 s.locals = [] := by
  unfold Calls.seen
  apply List.flatMap_eq_nil_iff.mpr
  rintro ⟨v,i⟩ mem
  exact free i v (List.mk_mem_zipIdx_iff_getElem?.mp mem)

theorem Ready.pop (r : Ready p b e g code sp y) (old : Int) :
    eng.perform p g (put e (tested e old y)) (.Return none) =
      eng.perform p g (state e) (.Return none) := by
  have clear : EchoClose.Free (tested e old y) :=
    written (written (written r.free (EchoCounter.wordFree _)) (EchoCounter.wordFree _))
      (EchoCounter.bitFree _)
  have base := unseen r.free
  unfold initial at base
  cases saved : (state e).calls.saved with
  | nil => exact (r.waiting saved).elim
  | cons up rest =>
    simp only [eng,HostLive.Machine.engine,HostLive.Machine.perform,HostLive.Machine.marked,
      Bool.false_eq_true,if_false,Calls.perform,put,HostLive.Machine.put,r.caller.active,
      r.caller.fn,r.caller.views,r.back,must,bind,Except.bind,require,pure,Except.pure,
      Calls.touched,List.all_nil,if_true,Calls.answer,saved,Calls.collect,base,unseen clear]
    rfl

theorem Ready.drops (r : Ready p b e g code sp y)
    (tick : Nat) (room : tick+2 ≤ b.steps) :
    Continuous.drops p b (atPC e code 10 tick) = some (atPC e code 12 (tick+2)) := by
  have at57 : code[10]? = _ := r.site 6
  have at58 : code[11]? = _ := r.site 7
  have at59 : code[12]? = _ := r.site 8
  simp only [Continuous.drops,atPC,EchoStart.cursor,EchoStart.run,Raw.step,Raw.dispatch,
    Raw.machine,Raw.advance,Raw.fetch,Option.map_some,Nat.reduceAdd,at57,at58,at59,
    EchoClose.suffix,List.getElem?_cons_succ,List.getElem?_cons_zero,
    Bool.and_false,ite_false,Bool.false_eq_true,Raw.plan,Raw.atom,Raw.act,
    Nat.not_lt_of_ge (by omega : tick+1 ≤ b.steps),
    Nat.not_lt_of_ge (by omega : tick+1+1 ≤ b.steps)]

theorem Ready.returns (r : Ready p b e g code sp y) (valid : Raw.Data.inRange .U64 old = true)
    (tick : Nat) :
    run p g b 1 (atPC e code 12 tick) (put e (tested e old y)) =
      run p g b 1 (atPC e code 12 tick) (state e) := by
  have at59 : code[12]? = _ := r.site 8
  have ok := r.consistent (r.fields valid).2.2
  have ready : ∀ n tail, (aligned b (EchoStart.cursor e.after.saved n tail) (state e) &&
      eng.shape p g (state e)) = true := by
    intro n tail
    have alignedAt := r.alignedAt
    rw [aligned,r.live] at alignedAt
    exact Bool.and_eq_true_iff.mpr ⟨alignedAt,r.shape⟩
  simp only [EchoStart.cursor] at ok ready
  simp only [run,ok,ready,atPC,EchoStart.cursor,effectAt,Raw.machine,Raw.advance,
    at59,EchoClose.suffix,List.getElem?_cons_succ,List.getElem?_cons_zero,
    Option.map_some,r.pop old]

#print axioms Ready.pop
#print axioms Ready.drops
#print axioms Ready.returns

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Terminal
