import HostWorkerSharedAligned

/-! Track the worker from the atomic reply through its conditional branch. -/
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

theorem fetchedAt (sites : EchoClose.Bundle p g loc body.code counter) (n : Nat) :
    body.code[4+n]? = (EchoClose.suffix loc)[n]? := by
  rw [← List.getElem?_drop,sites.suffixAt]

theorem choice [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter) (live : EchoClose.Live t x y)
    (range : Raw.Data.inRange .U64 old = true)
    (typedAt : typed p g (EchoClose.saved t (second w x).status) = true)
    (depth : 1 < b.depth) (room : 23 ≤ b.steps) :
    let k := resumed w body x t old
    let c := atChoice w body loc (decide (y ≠ 0))
    let m := returned w t x y old
    run p g b 3 k.ctrl k.data.host = some (c,m) ∧ alignedService p g b c m = true := by
  have d := call.carried
  have who : EchoReceive.Caller p g w.data.host.calls :=
    ⟨sites.worker,by rw [d.service],by rw [d.service],worker.receive.types⟩
  have ops := live.steps (w := (after w x t).world) sites.shape
    (w.data.host.tape 1 (EchoClose.net x)).property range
  have fit : fits p true 64 (.Int .U64) (EchoCounter.word old) = true :=
    Static.hasFits (by rfl) (.number range)
  let a := EchoClose.fetched t (second w x).status old
  let h := EchoClose.kept t (second w x).status old
  let u := finalStore w t x y old
  let m := service w x t
  have va : typed p g a = true := EchoClose.typedPut typedAt sites.shape (i := 35) (by decide) fit
  have vh : typed p g h = true := EchoClose.typedPut va sites.shape (i := 36) (by decide) fit
  have vu : typed p g u = true := EchoClose.typedPut vh sites.shape (i := 37) (ty := .Bool)
    (by decide) (Static.hasFits (by rfl) .bit)
  have one : eng.perform p g (m a) (EchoClose.keep 35 36) = .ok {data := m h} :=
    EchoReceive.ordinary (k := EchoClose.keep 35 36) (s := a) (t := h) (a := {}) who rfl ops.copyOld
  have two : eng.perform p g (m h) EchoClose.test = .ok {data := m u} :=
    EchoReceive.ordinary (k := EchoClose.test) (s := h) (t := u) (a := {}) who rfl ops.compare
  have three : eng.perform p g (m u) (.If (.Copy 37) (EchoClose.taken loc) []) =
      .ok {data := m u,advice := {condition := decide (y ≠ 0)}} :=
    EchoReceive.ordinary (k := .If (.Copy 37) (EchoClose.taken loc) []) (s := u) (t := u)
      (a := {condition := decide (y ≠ 0)}) who rfl ops.condition
  have ra := serviceShape (t := t) call sites depth _ va
  have rh := serviceShape (t := t) call sites depth _ vh
  have ru := serviceShape (t := t) call sites depth _ vu
  have at53 : body.code[7]? = _ := fetchedAt sites 3
  have at54 : body.code[8]? = _ := fetchedAt sites 4
  have at55 : body.code[9]? = _ := fetchedAt sites 5
  change run p g b 3 (WorkerTurn.control w body) (m a) =
    some (atChoice w body loc (decide (y ≠ 0)),m u) ∧ _
  refine ⟨?_,ru _ _⟩
  unfold alignedService at ra rh ru
  change ∀ n tail, (aligned b (EchoStart.cursor w.ctrl.saved n tail) (m a) &&
    eng.shape p g (m a)) = true at ra
  change ∀ n tail, (aligned b (EchoStart.cursor w.ctrl.saved n tail) (m h) &&
    eng.shape p g (m h)) = true at rh
  change ∀ n tail, (aligned b (EchoStart.cursor w.ctrl.saved n tail) (m u) &&
    eng.shape p g (m u)) = true at ru
  simp only [EchoStart.cursor] at ra rh ru
  simp only [EchoClose.keep,EchoClose.test] at one two
  cases eq : decide (y ≠ 0) <;>
    simp only [eq,EchoClose.taken] at three <;>
    simp only [EchoClose.keep,EchoClose.test,run,WorkerTurn.control,EchoStart.cursor,ra,rh,ru,spent,effectAt,
    Raw.step,Raw.dispatch,Raw.plan,Raw.act,Raw.atom,Raw.moving,Raw.Config.set,
    Bool.and_false,Bool.false_eq_true,ite_false,ite_true,one,two,three,
    Nat.not_lt_of_ge (by omega : 21 ≤ b.steps),
    Nat.not_lt_of_ge (by omega : 22 ≤ b.steps),Nat.not_lt_of_ge room,
    Raw.machine,Raw.advance,Option.map_some,Nat.reduceAdd,Raw.fetch,at53,at54,at55,
    EchoClose.suffix,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.isSome_some,
    Nat.not_le_of_lt (by omega : 20 < b.steps),Nat.not_le_of_lt (by omega : 21 < b.steps),
    Nat.not_le_of_lt (by omega : 22 < b.steps),decide_false,Bool.not_false,Bool.and_self,
    guard,pure,Option.bind_eq_bind,Option.bind_some] <;> rfl

#print axioms choice
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
