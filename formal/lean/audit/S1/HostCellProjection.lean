import HostMutexJoined
import HostEchoLaunch

/-! Compare the shared setup with both registered cell actions. The
    returned frame never contains a rejected handle. The registry and
    the ordinary heap's private allocation stock are separate. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex
open Raw.Full SharedCells
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {t : Ticket}

def prior := fun (_ : Nat) => (none : Option S1.Value)

theorem Window.initialFrame (h : Window p t) : t.change.after.aux = prior := by
  have frame := (made h.first).frame
  obtain ⟨_,_,_,_,_,_,trace⟩ := (actual h.read).state
  exact (congrArg (fun s => s.aux) frame).trans (trace (fun _ => false)).blank

theorem Window.rejection (h : Window p t) (o : Heap.Oracle) :
    (t.rejected o).data.next = 1 ∧ (t.rejected o).aux = prior := by
  refine ⟨(h.options o).2.2.2.1,?_⟩
  funext i
  by_cases x : i = 9 <;> by_cases y : i = 8 <;>
    simp [Ticket.rejected,Ticket.sent,output,initial,created,published,denied,optionSlot,
      setSlot,h.initialFrame,x,y,prior]

theorem Window.acceptance (h : Window p t) (o : Heap.Oracle) :
    (t.accepted o).data.next = 1 ∧
    (t.accepted o).aux = setSlot prior 12 (some (wrapped cells.mu)) := by
  refine ⟨(h.options o).2.2.2.1,?_⟩
  funext i
  by_cases z : i = 12
  · subst i; rfl
  by_cases x : i = 9 <;> by_cases y : i = 8 <;>
    simp [Ticket.accepted,Ticket.sent,output,initial,created,published,installed,optionSlot,
      setSlot,h.initialFrame,z,x,y,prior]

abbrev Cursor := Raw.Config Raw.Window

def afterCounter (t : Ticket) (o : Heap.Oracle) (a b : Cursor) :=
  counterResult o (t.accepted o) a b 2 3

theorem Window.complete (h : Window p t) (o : Heap.Oracle) (a b c : Cursor) :
    let q := installed (afterCounter t o a b) c .atomic cells.atom
    q.data.next = 2 ∧ q.aux = EchoShared.install prior cells.mu cells.atom := by
  obtain ⟨step,keep⟩ := h.acceptance o
  constructor
  · exact congrArg Nat.succ step
  funext i
  by_cases z : i = 17
  · subst i; rfl
  by_cases x : i = 14 <;> by_cases y : i = 13 <;>
    simp [EchoShared.install,installed,afterCounter,counterResult,published,register,optionSlot,
      keep,setSlot,z,x,y,prior]

theorem Window.rolledBack (h : Window p t) (o : Heap.Oracle) (a b c : Cursor) :
    let q := denied (afterCounter t o a b) c .atomic
    q.data.next = 2 ∧ q.aux = prior := by
  obtain ⟨step,keep⟩ := h.acceptance o
  constructor
  · exact congrArg Nat.succ step
  funext i
  by_cases z : i = 12
  · subst i; rfl
  by_cases x : i = 14 <;> by_cases y : i = 13 <;>
    simp [denied,afterCounter,counterResult,published,register,optionSlot,
      keep,setSlot,z,x,y,prior]

variable {s : Chain}

def Chain.lastNode (s : Chain) (o : Heap.Oracle) :=
  if o 0 then if o 1 then s.success o else s.failed o else s.declined o

def status (o : Heap.Oracle) : Option Nat :=
  if o 0 && o 1 then none else some 2

theorem Ready.agrees (h : Ready p s) (o : Heap.Oracle) :
    let q := s.lastNode o
    Separate q ∧ EchoShared.build o 0 prior cells.mu cells.atom =
      some (q.data.next,status o,q.aux) := by
  have accepted : (s.success o).data.next = 2 ∧
      (s.success o).aux = EchoShared.install prior cells.mu cells.atom :=
    h.first.complete o s.ctrl s.next s.yes
  have refused : (s.failed o).data.next = 2 ∧ (s.failed o).aux = prior :=
    h.first.rolledBack o s.ctrl s.next s.no
  have stop : (s.declined o).data.next = 1 ∧ (s.declined o).aux = prior := h.first.rejection o
  have projected := EchoShared.setupValues (s := prior) cells.mu cells.atom o 0 rfl rfl
  dsimp only
  rw [projected]
  cases first : o 0 with
  | false =>
    simp only [Chain.lastNode,status,EchoShared.result,first,Bool.false_and,Bool.false_eq_true,
      if_false,stop.1,stop.2]
    exact ⟨(h.early first).2.1,trivial⟩
  | true =>
    cases next : o 1 with
    | false =>
      simp only [Chain.lastNode,status,EchoShared.result,first,next,Bool.true_and,Bool.false_eq_true,
        if_false,if_true,refused.1,refused.2]
      exact ⟨(h.fail first next).2.1,trivial⟩
    | true =>
      simp only [Chain.lastNode,status,EchoShared.result,first,next,Bool.true_and,
        if_true,accepted.1,accepted.2]
      exact ⟨(h.finish first next).2.1,trivial⟩

def attach (q : Start) (socket parent : Int) : HostSpawn.Snapshot :=
  let u := setSlot q.aux 21 (some (S1.Value.num .u64 parent))
  ⟨setSlot u 27 (some (S1.Value.num .i64 socket)),{cells := [cells.mu,cells.atom]}⟩

theorem Ready.links [Raw.Full.Goal.Meaning] {f : Schema.Func} {out : Raw.Full.Goal.Out}
    {x y : Int} {o : Heap.Oracle} {up : Store}
    (h : Ready p s) (one : o 0 = true) (two : o 1 = true)
    (checked : EchoParent.Launch.inspect p = some (f,out))
    (conn : up.locals[27]? = some (number x .I64))
    (wake : up.locals[21]? = some (number y .U64))
    (positive : 0 ≤ x) (signed : Raw.Data.inRange .I64 x = true)
    (unsigned : Raw.Data.inRange .U64 y = true) :
    attach (s.lastNode o) x y = cells.parent x y ∧
    EchoParent.Fork p cells x y up ∧ EchoParent.Launch.Delivered p f out cells x y := by
  have shared : EchoShared.check p = true := by
    simp only [EchoParent.Launch.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Static.guarded,Bool.and_eq_true] at checked
    exact checked.choose_spec.1.1
  have atFork : EchoParent.Fork p cells x y up :=
    ⟨conn,wake,positive,signed,unsigned,EchoParent.parentReady shared cells signed unsigned⟩
  have live : (s.success o).aux = EchoShared.install prior cells.mu cells.atom :=
    (h.first.complete o s.ctrl s.next s.yes).2
  refine ⟨?_,atFork,EchoParent.Launch.delivers checked atFork⟩
  simp only [Chain.lastNode,one,two,if_true,attach,live]
  rfl

#print axioms Ready.agrees
#print axioms Ready.links

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex
