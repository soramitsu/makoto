import HostMixedStart

/-! Compute the first direct call in the stack interpreter and lift its
    result through the host and allocation layers, retaining the caller. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192


namespace Startup
variable {p : Schema.Program} {f g : Func} {t : Store} {obs : Machine.Obs}

def child (g : Func) (s : Calls.State) : Calls.State :=
  ⟨⟨8,fresh g,[],[],some 0⟩,s.input,s.live :: s.saved,s.room-1⟩

theorem invoke (h : Shape p f g t) (s : Calls.State)
    (id : s.live.fid = 10) (clear : s.live.views = []) :
    Calls.perform p s launch =
      if 0 < s.room then .ok {data := child g s} else .error .limit := by
  obtain ⟨st,tail,code⟩ := h.target
  have op : Calls.opOf g = none := by simp [Calls.opOf,code]
  have noOutput : Calls.output g (some 0) [] [] = none := by simp [Calls.output,code]
  have no : Calls.readTarget g (some 0) [] [] = false := by simp [Calls.readTarget,code]
  have loan : Calls.lend p (Calls.elems p g) s.live.store 0 g.params [] =
      some ([],[],[],s.live.store) := by rw [h.child]; rfl
  simp only [launch,Calls.perform,id,h.caller,must,clear,bind,Except.bind]
  change Calls.reach p s (some 0) 8 [] [] = _
  simp only [Calls.reach,h.callee,must,bind,Except.bind,op,noOutput,no,Bool.false_eq_true,ite_false]
  simp only [Calls.call,h.callee,must,bind,Except.bind,h.sig,loan,require,decide_eq_true_eq]
  by_cases room : 0 < s.room <;> simp only [room,ite_true,ite_false] <;> rfl

def entered (g : Func) (s : HostReserve.VC.State) : HostReserve.VC.State :=
  {s with calls := child g s.calls}

theorem typedCall (h : Shape p f g t) (a : HostReserve.VC.Input) (id : a.fid = 10) :
    Calls.shape p (entered g (boot a f t)).calls = true := by
  simp only [entered,boot,child,Calls.boot,id,Calls.shape,Calls.State.acts,List.all_cons,
    h.caller,h.callee,h.outer,h.inner]
  rfl

def cursor (i : Nat) (span : Span) (rest : Raw.Block) : Raw.Config Raw.Window :=
  ⟨Raw.start Raw.machine 10 (⟨launch,i,span⟩ :: rest),[],0⟩

theorem effect (h : Shape p f g t) (s : HostReserve.VC.State)
    (id : s.calls.live.fid = 10) (clear : s.calls.live.views = [])
    (i : Nat) (span : Span) (rest : Raw.Block) (bit : Bool) (x : Machine.Choice obs) :
    select (operation Raw.machine p f s (cursor i span rest).live.stack) bit x =
      if 0 < s.calls.room then .ok {data := entered g s} else .error .limit := by
  have reserve : HostReserve.marked p launch = false := by
    simp [launch,HostReserve.marked,h.callee,h.localFn]
  have box : HostBox.marked p launch = false := by
    simp [launch,HostBox.marked,h.callee,h.localFn]
  have host : Machine.marked p launch = false := by
    simp [launch,Machine.marked,h.callee,h.localFn]
  change strip (HostReserve.perform (fun _ => bit) p (attach s (fun _ => x)) launch) = _
  simp only [HostReserve.perform,reserve,Bool.false_eq_true,ite_false,HostBox.perform,box,
    attach,Machine.perform,host,invoke h s.calls id clear]
  split <;> rfl

#print axioms invoke
#print axioms typedCall
#print axioms effect
end Startup
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
