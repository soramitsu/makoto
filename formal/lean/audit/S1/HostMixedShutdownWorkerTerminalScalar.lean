import HostMixedShutdownWorkerTerminalFrame

/-! The old counter word is copied from 35 to 36. The test that
    controls notification uses the waiter at 3, never that copy. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Terminal
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

open WorkerTurn (Mem Config)
variable {p : Schema.Program} {b : Raw.Budget} {e : Continuous.Counter}
    {g : Func} {code : Raw.Block} {sp : Nat → Span} {old y : Int}
    {s : Store} {m : Mutex.Machine}

open EchoCounter (copied word wordFree wordLive bitLive bitFree writable)

theorem Ready.vacant (r : Ready p b e g code sp y) (i : Nat) (le : i ≤ 37) :
    writable (initial e) i := by
  have found := List.getElem?_eq_getElem (Nat.lt_of_le_of_lt le r.capacity)
  exact ⟨_,found,r.free i _ found⟩

theorem Ready.parent (r : Ready p b e g code sp y) (old : Int) :
    (fetched e old).locals[3]? = some (word y) ∧
    readOperand (tested e old y) (.Copy 3) = some (word y,tested e old y) := by
  refine ⟨by simpa [fetched,EchoCounter.put] using r.parentAt,?_⟩
  apply copied _ (wordLive _) (wordFree _)
  simpa [tested,kept,fetched,EchoCounter.put] using r.parentAt

theorem Ready.fields (r : Ready p b e g code sp y) (valid : Raw.Data.inRange .U64 old = true) :
    typed p g (fetched e old) = true ∧
    typed p g (kept e old) = true ∧
    typed p g (tested e old y) = true := by
  have fit : fits p true 64 (.Int .U64) (word old) = true :=
    Static.hasFits (by rfl) (.number valid)
  have a : typed p g (fetched e old) = true :=
    EchoClose.typedPut r.typedAt r.layout (i := 35) (by decide) fit
  have h : typed p g (kept e old) = true :=
    EchoClose.typedPut a r.layout (i := 36) (by decide) fit
  exact ⟨a,h,EchoClose.typedPut h r.layout (i := 37) (ty := .Bool)
    (by decide) (Static.hasFits (by rfl) .bit)⟩

theorem Ready.effects (r : Ready p b e g code sp y) (old : Int) :
    eng.perform p g (put e (fetched e old)) (EchoClose.keep 35 36) =
      .ok {data := put e (kept e old)} ∧
    eng.perform p g (put e (kept e old)) EchoClose.test =
      .ok {data := put e (tested e old y)} ∧
    eng.perform p g (put e (tested e old y)) (.If (.Copy 37) (EchoClose.taken sp) []) =
      .ok {data := put e (tested e old y),advice := {condition := decide (y ≠ 0)}} := by
  have at35 : (fetched e old).locals[35]? = some (word old) :=
    (EchoCounter.installed (r.vacant 35 (by decide)) (wordLive _)).2.1
  have free36 : writable (fetched e old) 36 := by
    simpa [writable,fetched,EchoCounter.put] using r.vacant 36 (by decide)
  have free37 : writable (kept e old) 37 := by
    simpa [writable,kept,fetched,EchoCounter.put] using r.vacant 37 (by decide)
  have at3 : (kept e old).locals[3]? = some (word y) := by
    simpa [kept,EchoCounter.put] using (r.parent old).1
  have at37 : (tested e old y).locals[37]? = some (bit (decide (y ≠ 0))) :=
    (EchoCounter.installed free37 (bitLive _)).2.1
  refine ⟨EchoReceive.ordinary (k := EchoClose.keep 35 36) (s := fetched e old)
    (t := kept e old) (a := {}) r.caller rfl
    (EchoClose.stored g free36 at35 (wordLive _) (wordFree _)),?_⟩
  refine ⟨EchoReceive.ordinary (k := EchoClose.test) (s := kept e old) (t := tested e old y)
    (a := {}) r.caller rfl (EchoClose.testStep g at3 free37),?_⟩
  apply EchoReceive.ordinary (k := .If (.Copy 37) (EchoClose.taken sp) [])
    (s := tested e old y) (t := tested e old y)
    (a := {condition := decide (y ≠ 0)}) r.caller rfl
  change Raw.Full.branch (tested e old y) (.Copy 37) = _
  rw [Raw.Full.branch,copied at37 (bitLive _) (bitFree _)]
  rfl

#print axioms Ready.vacant
#print axioms Ready.parent
#print axioms Ready.fields
#print axioms Ready.effects

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Terminal
