import HostCellMinimumFrame

/-! Evaluate the two conditions of the frame loop's short-circuit
    conjunction against the live parser arguments. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open Raw (Advice Config Spine)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

namespace Frame
open EchoReceive (put numberLive numberFree copy putOther bitLive bitFree)
variable {p : Schema.Program} {f : Func} {m : Mem} {xs : List Int}

private theorem fresh4 (ok : Initial p f m xs) :
    (length m xs).calls.live.store.locals[4]? = some Raw.Full.empty := by
  simp [length,zeros,change,HostLive.Machine.put,put]
  exact ok.blank 4 (by decide) (by decide)

private theorem fresh6 (ok : Initial p f m xs) :
    (first m xs).calls.live.store.locals[6]? = some Raw.Full.empty := by
  simp [first,length,zeros,change,HostLive.Machine.put,put]
  exact ok.blank 6 (by decide) (by decide)

private theorem fresh5 (ok : Initial p f m xs) :
    (second m xs).calls.live.store.locals[5]? = some Raw.Full.empty := by
  simp [second,first,length,zeros,change,HostLive.Machine.put,put]
  exact ok.blank 5 (by decide) (by decide)

theorem nonempty (ok : Initial p f m xs) :
    HostLive.Machine.perform p (length m xs) (.Let 4 (.Binary .Lt (.Copy 2) (.Copy 3))) =
      .ok {data := first m xs} := by
  have left : (length m xs).calls.live.store.locals[2]? = some (number 0 .Usize) :=
    (putOther (by decide : 3 ≠ 2)).trans (assigned m 2 _ (ok.blank _ (by decide) (by decide)))
  have fresh : (zeros m).calls.live.store.locals[3]? = some Raw.Full.empty :=
    (putOther (by decide : 2 ≠ 3)).trans (ok.blank 3 (by decide) (by decide))
  have right := assigned (zeros m) 3 (number xs.length .Usize) fresh
  exact write (m := length m xs) ok.here ok.views (fresh4 ok) (by decide)
    (less left right ok.positive) (bitLive _)

theorem branch (ok : Initial p f m xs) (h : Shape) :
    HostLive.Machine.perform p (first m xs) (.If (.Copy 4) h.yes h.no) =
      .ok {data := first m xs,advice := {condition := true}} := by
  have fid : (first m xs).calls.live.fid = m.calls.live.fid := rfl
  have here : (first m xs).calls.live.store.locals[4]? = some (bit true) :=
    assigned _ _ _ (fresh4 ok)
  simp only [HostLive.Machine.perform,HostLive.Machine.marked,HostLive.Machine.ordinary,
    Calls.perform,fid,ok.here,Calls.touched,Calls.inside,Raw.Full.perform,Raw.Full.branch,
    copy here (bitLive _) (bitFree _),must,require,bind,Except.bind,pure,Except.pure]
  rfl

theorem within (ok : Initial p f m xs) :
    HostLive.Machine.perform p (first m xs) (.Let 6 (.Binary .Lt (.Copy 2) (.Copy 1))) =
      .ok {data := second m xs} := by
  have left : (first m xs).calls.live.store.locals[2]? = some (number 0 .Usize) :=
    (putOther (by decide : 4 ≠ 2)).trans ((putOther (by decide : 3 ≠ 2)).trans
      (assigned m 2 _ (ok.blank _ (by decide) (by decide))))
  have right : (first m xs).calls.live.store.locals[1]? = some (number (4096 : Nat) .Usize) := by
    simp [first,length,zeros,change,HostLive.Machine.put,put,ok.size]
  exact write (m := first m xs) ok.here ok.views (fresh6 ok) (by decide)
    (less left right (by decide)) (bitLive _)

theorem guardValue (ok : Initial p f m xs) :
    HostLive.Machine.perform p (second m xs) (.Let 5 (.Use (.Copy 6))) =
      .ok {data := valid m xs} := by
  have here : (second m xs).calls.live.store.locals[6]? = some (bit true) :=
    assigned _ _ _ (fresh6 ok)
  refine write (m := second m xs) ok.here ok.views (fresh5 ok) (by decide) ?_ (bitLive _)
  rw [compute,copy here (bitLive _) (bitFree _)]
  rfl

theorem taken (ok : Initial p f m xs) :
    (HostLive.Machine.engine emptyObs).branch (valid m xs) (.Copy 5) =
      .ok {data := valid m xs,advice := {condition := true}} := by
  have here : (valid m xs).calls.live.store.locals[5]? = some (bit true) :=
    assigned _ _ _ (fresh5 ok)
  simp only [HostLive.Machine.engine,HostLive.Machine.ordinary,Calls.branch,Calls.moved,
    Raw.Full.branch,copy here (bitLive _) (bitFree _),must,require,bind,Except.bind,pure,Except.pure]
  rfl

#print axioms nonempty
#print axioms branch
#print axioms within
#print axioms guardValue
#print axioms taken
end Frame
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum
