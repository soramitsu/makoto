import HostWorkerSharedDrops

/-! Restore and return from the original captured caller after the
    reference drops. The closure and service use the same task budget. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y old : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}

theorem serviceReturn [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (sites : EchoClose.Bundle p g loc body.code counter) (live : EchoClose.Live t x y)
    (shape : alignedService p g b (atChoice w body loc (decide (y ≠ 0)))
      (returned w t x y old) = true)
    (depth : 1 < b.depth) (tick : Nat) (room : tick + 1 ≤ b.steps)
    {args : List Arg} {a c : Span} (caller : w.ctrl.saved = [EchoClosure.caller args a c 1]) :
    run p g b 1 (dropAt w body 12 tick) (returned w t x y old) =
      some (⟨EchoClosure.caller args a c 1,[],tick+1⟩,restored w t b x y old) := by
  have at59 : body.code[12]? = _ := fetchedAt sites 8
  have ok : (aligned b (dropAt w body 12 tick) (returned w t x y old) &&
    eng.shape p g (returned w t x y old)) = true := shape
  have op : eng.perform p g (returned w t x y old) (.Return none) =
    .ok {data := restored w t b x y old} := pop call sites live old
  have back := restoredShape (t := t) (old := old) call depth args a c (tick+1)
  unfold alignedService at back
  simp only [run,ok]
  simp only [dropAt,EchoStart.cursor,spent,effectAt,Raw.machine,Raw.fetch,Raw.advance,
    at59,EchoClose.suffix,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,
    Option.isSome_some,Nat.not_le_of_lt room,decide_false,Bool.and_false,
    guard,ite_true,ite_false,pure,Option.bind_eq_bind,op,Raw.step,Raw.dispatch,Raw.plan,
    Raw.act,Bool.false_eq_true,Nat.not_lt_of_ge room,caller,back]
  rfl

theorem closureReturn [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (worker : EchoStart.Worker p g body sp) (depth : 1 < b.depth)
    (args : List Arg) (a c : Span) (tick : Nat) (room : tick+1 ≤ b.steps) :
    exit p g b ⟨EchoClosure.caller args a c 1,[],tick⟩ (restored w t b x y old) =
      some ⟨EchoClosure.caller args a c 2,[],tick+1⟩ := by
  have back := restoredShape (t := t) (old := old) call depth args a c tick
  rw [alignedService,Bool.and_eq_true] at back
  have h := back
  have ret := answer worker w t b x y old
  have op : eng.perform p g (restored w t b x y old) (.Return none) =
    .ok {data := restored w t b x y old,result := some Raw.Full.unit} := ret.1
  have done : eng.finish p g (restored w t b x y old) Raw.Full.unit = true := ret.2
  simp only [EchoClosure.caller,EchoClosure.callBody] at h
  simp only [exit,EchoClosure.caller,EchoClosure.callBody,Raw.machine,Raw.advance,
    Raw.fetch,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,
    beq_self_eq_true,List.isEmpty_nil,h.1,h.2,Bool.and_self,guard,ite_true,pure,
    Option.bind_eq_bind,effectAt,op,done,Raw.step,Raw.dispatch,Raw.plan,Raw.act,
    Nat.not_lt_of_ge room,Bool.and_false,Bool.false_eq_true,ite_false]
  rfl

#print axioms serviceReturn
#print axioms closureReturn
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
