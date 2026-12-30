import HostMixedShutdownWritebackDecrement

/-! The source block ends at 46. Pop it without spending a tick,
    run the loop-top charge and evaluate the repeated length guard
    against the updated counter in slot 5. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Slide
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Worker (IOState)
open Raw.EchoBudget.Guards (Watch Bound Caller sampled)
open Raw (erase machine)
variable {p : Schema.Program} {g f shift : Func} {worker b : Raw.Budget}
    {x : Context} {c d e : Config} {m u v : Mem} {s t : Store} {a : Raw.Advice}
    {first view next : Watch} {initial : Config} {before : Mem} {answer : Calls.State}
variable {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n acc : Nat} {xs ys : List Int} {h : Calls.State} {w : IOState emptyObs}
    {code : Raw.Block} {start leave : Span}
open EchoWriteback (Entry Slots atSlot)
open EchoReceive (put putOther)

def atTest (saved : EchoStart.Saved) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (j : Nat) := EchoStart.cursor saved j (.loop (Scan.scanLoop inner) .head false :: body.inside 16)

theorem toTest (source : Nested.After.Source inner start leave)
    (who : EchoReceive.Caller p g h) (types : Scan.types p = true)
    (slots : Slots t) (used : t.locals[5]? = some (number n .Usize))
    (ready : alignedService p g worker (ending saved body inner j) (data h t w) = true)
    (paid : Credit p worker (ending saved body inner j) view) :
    let m := data h (EchoFrameCall.headState t n) w
    let d := atTest saved body inner (j+2)
    Passage p g worker (ending saved body inner j) (data h t w) d m ∧
      alignedService p g worker d m = true ∧ Credit p worker d view ∧
      eng.branch m (.Copy 19) = .ok ⟨m,{condition := decide (0 < n)},none⟩ := by
  have len : inner.body.length = 18 := by
    have eq := congrArg List.length source
    simp only [EchoWriteback.kinds,List.length_map,List.length_drop] at eq
    change inner.body.length - 9 = 9 at eq
    omega
  have last : inner.body[18]? = none := List.getElem?_eq_none (by omega)
  let stop := EchoStart.cursor saved j (.loop (Scan.scanLoop inner) .body false :: body.inside 16)
  let top := EchoStart.cursor saved j (.loop (Scan.scanLoop inner) .top false :: body.inside 16)
  let tail := Raw.Cont.loop (Scan.scanLoop inner) .head false :: body.inside 16
  let head := EchoStart.cursor saved (j+1) (.block ⟨(Scan.scanLoop inner).head,0⟩ :: tail)
  have empty : spent machine worker (ending saved body inner j) = false := by
    simp [spent,machine,ending,EchoStart.cursor,Scan.waiting,Raw.advance,last]
  obtain ⟨pop,a⟩ := paid.expense (a := {}) (d := stop) (u := data h t w) (next := view)
    empty (by simp [ending,EchoStart.cursor,Scan.waiting,Raw.Full.place,machine,Raw.advance,last])
    ready (by simp [ending,EchoStart.cursor,Scan.waiting,effectAt,machine,Raw.advance,last])
    (by simp [ending,EchoStart.cursor,Scan.waiting,Raw.step,Raw.dispatch,machine,Raw.advance,last,
      Raw.fetch,Raw.moving,Raw.Config.set,stop])
    (by simp [ending,erase,Raw.eraseFrame,Raw.eraseCont,machine,EchoStart.cursor,Scan.waiting,
      List.drop_eq_nil_of_le (show inner.body.length ≤ 18 by omega),Watch.check])
  have ok := activeType who ready
  obtain ⟨move,b⟩ := a.expense (a := {}) (d := top) (u := data h t w) (next := view)
    rfl (by change (22 : Nat) < 47;decide) (during (z := w) who ready ok) rfl ⟨rfl,rfl⟩ rfl
  have can : spent machine worker top = false := by
    obtain ⟨_,_,credit⟩ := b
    exact Raw.EchoBudget.notSpent credit
  have room : j < worker.steps := by simpa [spent,top,EchoStart.cursor] using can
  obtain ⟨tick,c⟩ := b.expense (a := {}) (d := head) (u := data h t w) (next := view) can
    (by change (22 : Nat) < 47;decide) (during (z := w) who ready ok) rfl
    (by
      simp only [Raw.step,Raw.dispatch,top,EchoStart.cursor,Raw.phaseStep,
        show ¬j+1 > worker.steps by omega,ite_false]
      exact ⟨rfl,rfl⟩) rfl
  obtain ⟨set,copy⟩ := EchoFrameCall.beginHead (w := w.world) (rs := w.tape) who slots used
  obtain ⟨compare,z⟩ := c.regular (pc := 23) (k := .Let 19 EchoFrameCall.headOp)
    (sp := inner.head) rfl (by decide) (during (z := w) who ready ok) set rfl
  simp only [Scan.types,who.fn,Option.any_some,Bool.and_eq_true] at types
  have fit : typed p g (EchoFrameCall.headState t n) = true :=
    localWrite ok types.1.1 (Static.hasFits (by rfl) .bit)
  intro m d
  obtain ⟨leave,r⟩ := z.expense (a := {}) (d := d) (u := m) (next := view)
    rfl (by change (0 : Nat) < 47;decide) (during (z := w) who ready fit) rfl ⟨rfl,rfl⟩ rfl
  refine ⟨pop.chain (move.chain (tick.chain (compare.chain leave))),during who ready fit,r,?_⟩
  simp only [eng,HostLive.Machine.engine,HostLive.Machine.ordinary,m,data,HostLive.Machine.put,
    Calls.branch,Calls.moved,Raw.Full.branch,copy,must,require,bind,Except.bind,pure,Except.pure]
  rfl

#print axioms toTest
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Slide
