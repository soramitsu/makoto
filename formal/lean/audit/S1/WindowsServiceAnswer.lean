import WindowsServiceClock

/-! Sharp costs of each disposition at a decoded entry. A change
    of clock allowance leaves the initial reserve stock untouched.
    A fuel change in the constructor case reruns stock preparation. -/
namespace Makoto.S1.WindowsSource.EchoLaunch
open Schema Raw.Full HostLive HostLive.StaticFlow.CellStep.Constructor
open HostLive.StaticFlow.CellStep Entry
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c z : Raw.Config Raw.Window} {s v : HostBox.Memory obs} {bs : List UInt8} {t : Store}
    {why : Raw.Full.Fault} {out : Dispatch.Result obs}

def Returned (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request obs)
    (f : Func) (c : Raw.Config Raw.Window) (t : Store) (ans : Dispatch.Rules.AnswerOf obs) :=
  Dispatch.Rules.Restored p f a ans ∧ ans.state.ticks ≤ a.budget.steps ∧
  0 < ans.choices.length ∧ ans.choices.length ≤ a.fuel ∧
  (∀ m, if ans.choices.length ≤ m then
      drive Raw.machine (Entry.engine obs a.oracle) p f a.budget m c
        (HostBox.start a f t) = .success ans
    else ∃ j ticks, drive Raw.machine (Entry.engine obs a.oracle) p f a.budget m c
        (HostBox.start a f t) = .rejected .limit j ticks) ∧
  ∀ steps, if ans.state.ticks ≤ steps then
      Dispatch.read bs (recap a steps) = .ordinary (.success ans)
    else LimitedRead bs (recap a steps)

def Paid (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request obs)
    (f : Func) (c : Raw.Config Raw.Window) (t : Store) : Dispatch.Result obs → Prop
  | .ordinary (.rejected e i ticks) => e = .limit ∧
    ∃ k z v, k ≤ a.fuel ∧ Live Raw.machine (Entry.engine obs a.oracle) p f a.budget k c
      (HostBox.start a f t) z v ∧
      Stops Raw.machine (Entry.engine obs a.oracle) p f a.budget (a.fuel-k) z v e i ticks
  | .ordinary (.success ans) => Returned bs p a f c t ans
  | .handoff w => Opening p a w f c t ∧ Inventory a f t w.data ∧
    ∃ k, k < a.fuel ∧ w.ctrl.ticks < a.budget.steps ∧
      Live Raw.machine (Entry.engine obs a.oracle) p f a.budget k c (HostBox.start a f t) w.ctrl w.data ∧
      ∀ fuel steps, let u := refuel (recap a steps) fuel
        if k < fuel ∧ w.ctrl.ticks < steps then
          ∃ y, Dispatch.read bs u = .handoff y ∧ y.ctrl = w.ctrl
        else LimitedRead bs u

theorem answer {ans : Dispatch.Rules.AnswerOf obs}
    (dec : Raw.decodeAll bs = some p) (ready : Boot p a f c t)
    (ok : Dispatch.read bs a = .ordinary (.success ans)) : Returned bs p a f c t ans := by
  let input : HostReserve.VC.Input := ⟨a.fid,a.args,a.budget,a.fuel,a.next,a.world,a.input⟩
  have begin : Dispatch.Rules.Initial p input f c t :=
    ⟨ready.1,ready.2.1,ready.2.2.1,ready.2.2.2⟩
  have saved := Dispatch.Rules.restored (o := a.oracle) (rs := a.tape) begin dec ok
  simp only [Dispatch.read,EchoLock.decodeExact,dec] at ok
  have run := (Dispatch.ordinary.mp ok).2
  simp only [HostReserve.enter,Nat.ne_of_gt ready.1,ite_false,
    ready.2.1,ready.2.2.1,ready.2.2.2] at run
  have zero := Transcript.startTick ready
  obtain ⟨pos,len,retry⟩ := history run
  refine ⟨saved,(paidDrive run).2.1 (by simp [zero]),pos,len,retry,?_⟩
  intro steps
  have paid := finalTick (u := (recap a steps).budget) run (by simp [zero]) rfl (by simp [zero])
  have raw : HostReserve.enter p (recap a steps) =
      drive Raw.machine (Entry.engine obs a.oracle) p f (recap a steps).budget a.fuel c
        (HostBox.start a f t) := by
    simp only [HostReserve.enter,recap,Nat.ne_of_gt ready.1,ite_false,
      ready.2.1,ready.2.2.1,ready.2.2.2]
    rfl
  rw [← raw] at paid
  split at paid
  · rename_i later
    rw [if_pos (show ans.state.ticks ≤ steps from later)]
    simp only [Dispatch.read,EchoLock.decodeExact,dec]
    exact Dispatch.returned paid
  · rename_i early
    obtain ⟨i,ticks,fail⟩ := paid
    rw [if_neg (show ¬ ans.state.ticks ≤ steps from early)]
    exact readLimit dec (limitOnly fail)

theorem charged (dec : Raw.decodeAll bs = some p) (ready : Boot p a f c t)
    (ok : OnlyLimit (Dispatch.read bs a)) : Paid bs p a f c t (Dispatch.read bs a) := by
  cases hit : Dispatch.read bs a with
  | handoff w =>
    simp only [Dispatch.read,EchoLock.decodeExact,dec] at hit
    obtain ⟨_,_,_,arrive⟩ := Dispatch.handoff.mp hit
    cases Option.some.inj (arrive.function.symm.trans ready.2.1)
    cases Option.some.inj (arrive.initial.symm.trans ready.2.2.1)
    cases Option.some.inj (arrive.prepared.symm.trans ready.2.2.2)
    exact ⟨arrive,arrive.owners,handoff dec arrive⟩
  | ordinary outcome =>
    cases outcome with
    | success ans => exact answer dec ready hit
    | rejected e i ticks =>
      refine ⟨ok _ _ _ hit,?_⟩
      simp only [Dispatch.read,EchoLock.decodeExact,dec] at hit
      have run := (Dispatch.ordinary.mp hit).2
      simp only [HostReserve.enter,Nat.ne_of_gt ready.1,ite_false,
        ready.2.1,ready.2.2.1,ready.2.2.2] at run
      exact locateFailure run

#print axioms answer
#print axioms charged
end Makoto.S1.WindowsSource.EchoLaunch
