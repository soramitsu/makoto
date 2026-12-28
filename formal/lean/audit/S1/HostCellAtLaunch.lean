import HostCellApproach

/-! Link the post-allocation state to the first worker arguments. Site
    numbers in both traces include zero for a block pop. The underlying
    driver chooses branches and supplies the network reply. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept
open Schema Raw.Full SharedCells HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Chain} {header launch q : Start}
    {o : Heap.Oracle} {f : Func} {out : Goal.Out} {n pc steps : Nat}

theorem polling (ok : poll q n = true) (typed : Raw.Data.inRange .U64 n = true) :
    EchoParent.Poll (store q) 1 0 0 n ∧ Worker.Joint.Listener.Late (store q) := by
  simp only [poll,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.isEmpty_iff,
    List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨size,owner⟩,tickets⟩,cap⟩,listener⟩,wake⟩,count⟩,free⟩,late⟩ := ok
  exact ⟨⟨⟨⟨by omega,fun i v slot => owner v (List.mem_of_getElem? slot)⟩,by omega,tickets⟩,
    by decide,by decide,cap,listener,wake,count,typed,free⟩,size,late⟩

structure InLoop (q : Start) (pc steps : Nat) : Prop where
  fid : q.ctrl.live.fid = 10
  alone : q.ctrl.saved = []
  clear : q.ctrl.live.unlock = false
  fresh : q.ctrl.live.waited = false
  ticks : q.ctrl.ticks = steps
  active : q.data.host.calls.live.fid = 10
  bottom : q.data.host.calls.saved = []
  views : q.data.host.calls.live.views = []
  back : q.data.host.calls.live.back = []
  stack : ∃ code l outer, q.ctrl.live.stack =
    [.block ⟨code,pc⟩,.loop l .body false,.block ⟨outer,22⟩] ∧ l.site = 32

theorem position (ok : atLoop q pc steps = true) : InLoop q pc steps := by
  simp only [atLoop,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨fid,alone⟩,clear⟩,fresh⟩,tick⟩,active⟩,bottom⟩,views⟩,back⟩,stack⟩ := ok
  refine ⟨fid,alone,clear,fresh,tick,active,bottom,views,back,?_⟩
  split at stack <;> try contradiction
  rename_i w l outer eq
  simp only [Bool.and_eq_true,beq_iff_eq] at stack
  obtain ⟨⟨next,atSite⟩,rest⟩ := stack
  exact ⟨w.body,l,outer.body,by rw [eq,← next,← rest],atSite⟩

theorem readCopy (ok : sharedCopy q = true) :
    ∃ w tail stmt next, q.ctrl.live.stack = .block w :: tail ∧
      Raw.machine.fetch w = some (stmt,next) ∧ EchoShared.instruction stmt = some (.copy 50 31 32 12) := by
  unfold sharedCopy at ok
  split at ok <;> try contradiction
  rename_i w tail stack
  obtain ⟨⟨stmt,next⟩,seen,recognize⟩ := (Option.any_eq_true ..).mp ok
  exact ⟨w,tail,stmt,next,stack,seen,beq_iff_eq.mp recognize⟩

theorem same (ready : Ready p s) (o : Heap.Oracle) : s.success o = s.success grant := by
  have fixedAux (a : Heap.Oracle) : (s.success a).aux = fixed :=
    (ready.first.complete a s.ctrl s.next s.yes).2
  have eq : (s.success o).aux = (s.success grant).aux := (fixedAux o).trans (fixedAux grant).symm
  exact congrArg (fun aux => Node.mk s.yes (s.success o).data aux) eq

structure Arrived (p : Schema.Program) (s : Chain) (header launch : Start) (o : Heap.Oracle) : Prop where
  joined : Mutex.join p = some s
  one : o 0 = true
  two : o 1 = true
  traces : ∃ f, p.fns[10]? = some f ∧
    Route p f o setupSites (s.lastNode o) header ∧ Route p f o acceptSites header launch
  atTop : InLoop header 0 45
  initial : EchoParent.Poll (store header) 1 0 0 0
  noWake : (store header).locals[18]? = some (bit true) ∧
    (store header).locals[19]? = some (number 0 .U64) ∧ (store header).locals[20]? = some empty
  before : header.data.host.world.history.length = 3
  atCopy : InLoop launch 10 57
  poll : EchoParent.Poll (store launch) 1 0 0 1
  late : Worker.Joint.Listener.Late (store launch)
  after : launch.data.host.world.history.length = 4
  accepted : (store launch).locals[26]? = some (number 1 .I64)
  socket : (store launch).locals[27]? = some (number 1 .I64)
  copy : ∃ w tail stmt next, launch.ctrl.live.stack = .block w :: tail ∧
    Raw.machine.fetch w = some (stmt,next) ∧ EchoShared.instruction stmt = some (.copy 50 31 32 12)
  holes : ∀ i ∈ [31,32,33,34,35], hole launch i = true
  separate : Separate launch
  frame : launch.aux = fixed
  cursor : launch.data.next = 2

theorem reached (ok : verify p = some (s,header,launch)) (o : Heap.Oracle)
    (one : o 0 = true) (two : o 1 = true) : Arrived p s header launch o := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨s,start,_,_,go,rfl,rfl,rfl⟩ := ok
  have ready := Mutex.joined start
  simp only [approach,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at go
  obtain ⟨f,entry,header,setup,_,top,launch,read,_,arrive,rfl,rfl⟩ := go
  simp only [headerCheck,Bool.and_eq_true,beq_iff_eq] at top
  obtain ⟨⟨⟨⟨⟨atTop,initial⟩,before⟩,on⟩,wake⟩,off⟩ := top
  simp only [launchCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at arrive
  obtain ⟨⟨⟨⟨⟨⟨atEnd,final⟩,after⟩,received⟩,socket⟩,copy⟩,holes⟩ := arrive
  have atStart : s.lastNode o = s.success grant := by
    simp only [Chain.lastNode,one,two,if_true,same ready o]
  have frame : (s.success grant).aux = fixed :=
    (ready.first.complete grant s.ctrl s.next s.yes).2
  have trace := traced frame (ready.finish (o := grant) rfl rfl).2.1 setup o
  obtain ⟨_,free,slots,hc,_⟩ := trace.result
  have later := traced (slots.trans frame) free read o
  obtain ⟨_,sep,tickets,lc,_⟩ := later.result
  have opened := polling final (by decide)
  refine ⟨start,one,two,⟨f,entry,atStart.symm ▸ trace,later⟩,position atTop,(polling initial (by decide)).1,
    ⟨on,wake,off⟩,before,position atEnd,opened.1,opened.2,after,received,socket,readCopy copy,
    holes,sep,tickets.trans (slots.trans frame),?_⟩
  exact lc.trans (hc.trans (ready.first.complete grant s.ctrl s.next s.yes).1)

theorem Arrived.links [Goal.Meaning] (a : Arrived p s header launch o)
    (check : EchoParent.Launch.inspect p = some (f,out)) :
    parentSlots launch = some (cells.parent 1 0) ∧ EchoParent.Fork p cells 1 0 (store launch) ∧
    EchoParent.Launch.Delivered p f out cells 1 0 := by
  obtain ⟨_,fork,delivered⟩ := (Mutex.joined a.joined).links a.one a.two check a.socket
    a.poll.parent (by decide) (by decide) (by decide)
  refine ⟨?_,fork,delivered⟩
  simp only [parentSlots,a.socket,a.poll.parent]
  change some (attach launch 1 0) = _
  simp only [attach,a.frame]
  rfl

#print axioms reached
#print axioms Arrived.links
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept
