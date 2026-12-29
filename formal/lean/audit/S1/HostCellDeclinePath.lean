import HostCellRunFork

/-! Ordinary execution on the refused spawn branch. The copyable error
    record remains at slot 38 throughout the close and the return to
    the loop. Check that each ordinary operation keeps this slot vacant
    in the scalar store, alongside the two shared reference slots. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decline
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

def budget : Raw.Budget := {root.budget with steps := 70}
def failed := (Post.released none).slots

variable {p : Schema.Program} {o : Heap.Oracle} {f : Func}
    {q t z : Start} {xs : List Nat} {stop final : Post.Config}

def bare (q : Start) : Start := {q with aux := fixed}

def ordinary (p : Schema.Program) (f : Func) : List Nat → Start → Option Start
  | [],q => some q
  | i::xs,q => do
    let t ← runPathAt budget p f [i] (bare q)
    guard ((store t).locals[38]? == some Raw.Full.empty)
    ordinary p f xs {t with aux := q.aux}

private theorem plain (frame : q.aux = failed) (free : Separate q) : Separate (bare q) := by
  intro i live
  apply free i
  rw [frame]
  by_cases eq : i = 38
  · subst i; rfl
  · simpa only [failed,Post.released,Option.isSome_none,Bool.false_eq_true,if_false,
      EchoDetach.failure,setSlot,eq] using live

private theorem kept (frame : q.aux = failed) (free : Separate t) (fixedSlots : t.aux = fixed)
    (clear : (store t).locals[38]? = some Raw.Full.empty) : Separate {t with aux := q.aux} := by
  intro i live
  by_cases eq : i = 38
  · subst i; exact clear
  · apply free i
    rw [fixedSlots]
    simpa only [frame,failed,Post.released,Option.isSome_none,Bool.false_eq_true,if_false,
      EchoDetach.failure,setSlot,eq] using live

theorem traced (frame : q.aux = failed) (free : Separate q)
    (path : ordinary p f xs q = some t) (o : Heap.Oracle) : RouteAt budget p f o xs q t := by
  induction xs generalizing q with
  | nil =>
    simp only [ordinary,Option.some.injEq] at path
    subst t
    exact .endAt _ free
  | cons i tail ih =>
    simp only [ordinary,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,beq_iff_eq] at path
    obtain ⟨u,step,_,clear,rest⟩ := path
    have walked := tracedAt rfl (plain frame free) step o
    have next := ih (q := {u with aux := q.aux}) frame (kept frame walked.result.2.1 walked.result.2.2.1 clear) rest
    cases walked with | step pos _ room move cursor stock done =>
    cases done
    exact .step pos free room move cursor stock next

def close : StmtKind := .Call (some 40) (.Fn 28) [.Value (.Copy 27)] []
def socket : HostLive.Site := ⟨.NetClose,40,28,[.scalar .I64 1],none,[]⟩

def closing (p : Schema.Program) (f : Func) (q : Start) : Bool :=
  q.data.host.calls.live.fid == 10 && HostLive.Machine.marked p close &&
    !HostReserve.marked p close && !HostBox.marked p close &&
    HostLive.Machine.writable q.data.host.calls socket &&
    match HostLive.prepare p f (store q) close with
    | some ⟨.NetClose,40,28,[.scalar .I64 1],none,[]⟩ => true
    | _ => false

def reply (q : Start) := (q.data.host.tape 0 socket).val

def closed (q : Start) : Memory :=
  let s := HostLive.write (store q) 40 none (Host.applyReply socket.call socket.initial (reply q))
  {q.data with host := ⟨HostLive.Machine.put q.data.host.calls s,
    Host.charge socket.call.op q.data.host.world,HostLive.Machine.tail q.data.host.tape⟩}

theorem closeAction (path : Post.Path p none z.ctrl stop final) (fn : p.fns[10]? = some f)
    (ready : closing p f (Post.continued z none final) = true) :
    let parent := Post.continued z none final
    effectAt Raw.machine (generic o) p f parent.data parent.ctrl.live.stack =
      .ok {data := closed parent} := by
  intro parent
  change closing p f parent = true at ready
  simp only [closing,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ready
  obtain ⟨⟨⟨⟨⟨id,marked⟩,reserve⟩,box⟩,free⟩,call⟩ := ready
  have prep : HostLive.prepare p f (store parent) close = some socket := by
    split at call <;> try contradiction
    assumption
  have checked : HostLive.Machine.check p parent.data.host.calls close = some (f,socket) := by
    unfold HostLive.Machine.check
    rw [id,fn]
    change HostLive.prepare p f parent.data.host.calls.live.store close = some socket at prep
    simp [prep,free,guard]
  have did : HostLive.step p f close emptyObs (store parent) parent.data.host.world (reply parent) =
      some ((closed parent).host.calls.live.store,(closed parent).host.world) :=
    (HostLive.completed prep).mpr ⟨(parent.data.host.tape 0 socket).property,rfl,rfl⟩
  obtain ⟨w,tail,x,next,stack,found,shape⟩ := path.close
  have head : parent.ctrl.live.stack = .block w :: tail := stack
  have kind : x.kind = close := congrArg Stmt.kind shape
  change HostLive.step p f close emptyObs parent.data.host.calls.live.store _
    (parent.data.host.tape 0 socket).val = _ at did
  simp only [effectAt,head,found,kind,generic,HostReserve.engine,HostReserve.perform,reserve,
    Bool.false_eq_true,if_false,HostBox.perform,box,HostLive.Machine.perform,marked,if_true,checked,did]
  rfl

#print axioms traced
#print axioms closeAction
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decline
