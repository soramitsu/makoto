import HostMixedCursorRuntime

/-! Host replies outside the deterministic output windows do not
    depend on the observation function. Check the whole declaration
    table before transporting a program. A fallback on unused sites
    makes the result a total contract-admitted tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {bs : List UInt8}
    {b : Raw.Budget} {obs target other : Machine.Obs} {o : Heap.Oracle}
    {s : HostBox.Memory obs} {stmt : StmtKind} {c : Raw.Config Raw.Window}

def allowed (f : Func) :=
  match f.intrinsic with
  | some (.Host op) => !Host.deterministic (Host.shape (HostDispatch.record op)).window
  | _ => true

def accepts (p : Schema.Program) := p.fns.all allowed

def observed (a : HostLive.Site) := Host.deterministic (Host.shape a.call.op).window

theorem untouched (ok : accepts p = true) {m : Calls.State} {a : HostLive.Site}
    (hit : Machine.check p m stmt = some (g,a)) : observed a = false := by
  obtain ⟨_,atSite,_⟩ := Machine.checked hit
  obtain ⟨h,slot,valid,_⟩ := (HostLive.prepared atSite).signature
  have pass := List.all_eq_true.mp ok h (List.mem_of_getElem? slot)
  rw [allowed,(HostSignatures.bodyless valid).1] at pass
  simpa [observed,HostLive.Site.call,request,HostDispatch.call] using pass

theorem transport {a : HostLive.Site} {r : Host.Reply} (same : observed a = false)
    (h : Host.Admitted obs a.call a.initial r) : Host.Admitted target a.call a.initial r :=
  ⟨h.1,h.2.1,fun det => False.elim (Bool.false_ne_true (same.symm.trans det)),h.2.2.2⟩

def tape (target : Machine.Obs) (rs : Machine.Tape obs) : Machine.Tape target :=
  fun i a => if h : observed a = false then
    ⟨(rs i a).val,transport h (rs i a).property⟩
  else Host.fallback target a.call a.initial

theorem keep {a : HostLive.Site} (ok : observed a = false) (rs : Machine.Tape obs) :
    (tape target rs i a).val = (rs i a).val := by simp [tape,ok]

theorem compose (rs : Machine.Tape obs) :
    tape other (tape target rs) = tape other rs := by
  funext i a
  apply Subtype.ext
  cases h : observed a <;> simp [tape,h]

theorem suffix (rs : Machine.Tape obs) :
    Machine.tail (tape target rs) = tape target (Machine.tail rs) := rfl

#print axioms untouched
#print axioms transport
#print axioms keep
#print axioms compose
#print axioms suffix
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
