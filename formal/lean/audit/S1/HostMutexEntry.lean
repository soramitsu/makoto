import HostMutexPrefix
import HostCellUnwrapFrame

/-! Instantiate the two transitions at the recovered root of the Echo
    parent and continue through the real option switch. The parent takes
    the denial branch when the first heap decision denies the wrapper. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex
open Schema Raw.Full SharedCells HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def initial (q : Start) : Pool emptyObs := ⟨Tasks.Table.empty.push (.live 10 q),Tasks.Table.empty⟩

structure Ticket where
  before : Start
  change : Change emptyObs
  cursor : Raw.Config Raw.Window
  yes : Raw.Config Raw.Window
  no : Raw.Config Raw.Window

def Ticket.sent (t : Ticket) (o : Heap.Oracle) : Start :=
  output (initial t.before) t.change o t.cursor

def Ticket.accepted (t : Ticket) (o : Heap.Oracle) : Start :=
  installed (t.sent o) t.yes .mutex (handle 1)

def Ticket.rejected (t : Ticket) (o : Heap.Oracle) : Start :=
  denied (t.sent o) t.no .mutex

def Ticket.pool (t : Ticket) (o : Heap.Oracle) : Pool emptyObs :=
  issued (initial t.before) t.change o t.cursor

def declaration (p : Schema.Program) : Bool :=
  p.fns[24]?.any fun f => f.name.modName == "@builtin" &&
    f.name.name == "mutex_new<echo::Stats>" && f.effects.isEmpty

def openWindow (p : Schema.Program) : Option Ticket := do
  guard (declaration p)
  let q ← locate p
  let d ← make p root.budget q
  let a := created d 1
  guard (hole a 9)
  let c ← advance p root.budget a (.take 13 9 34 8)
  let u := output (initial q) d grant c
  guard (hole u 10 && hole u 11 && hole u 12)
  let yes ← unwrapPath p root.budget u .mutex true
  let no ← unwrapPath p root.budget u .mutex false
  return ⟨q,d,c,yes,no⟩

structure Window (p : Schema.Program) (t : Ticket) : Prop where
  exactName : declaration p = true
  read : locate p = some t.before
  first : make p root.budget t.before = some t.change
  vacant : hole (created t.change 1) 9 = true
  second : advance p root.budget (created t.change 1) (.take 13 9 34 8) = some t.cursor
  ten : ∀ o, hole (t.sent o) 10 = true
  eleven : ∀ o, hole (t.sent o) 11 = true
  twelve : ∀ o, hole (t.sent o) 12 = true
  yes : ∀ o, unwrapPath p root.budget (t.sent o) .mutex true = some t.yes
  no : ∀ o, unwrapPath p root.budget (t.sent o) .mutex false = some t.no

variable {p : Schema.Program} {t : Ticket}

theorem opened (ok : openWindow p = some t) : Window p t := by
  simp only [openWindow,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,name,q,read,d,first,_,vacant,c,second,_,⟨⟨ten,eleven⟩,twelve⟩,
    yes,go,no,deny,rfl⟩ := ok
  exact ⟨name,read,first,vacant,second,fun _ => ten,fun _ => eleven,fun _ => twelve,
    fun _ => go,fun _ => deny⟩

theorem Window.pair (h : Window p t) (o : Heap.Oracle) (rest : Start → Action emptyObs) :
    Pair p root.budget o (driver p root.budget o rest) (initial t.before)
      t.before t.change t.cursor :=
  schedule (r := initial t.before) (p := p) (q := t.before) (d := t.change) rfl (Tasks.Table.valid_empty (fun _ v => cell p v)) (actual h.read).separate h.first h.second h.vacant o rest

theorem Window.options (h : Window p t) (o : Heap.Oracle) :
    t.change.value = EchoLock.stats 0 0 ∧
    (t.pool o).cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩ ∧
    (t.pool o).tasks.read 1 = some (.live 10 (t.sent o)) ∧
    (t.sent o).data.next = 1 ∧
    (o 0 = true → unwrap p root.budget (t.sent o) .mutex = some (t.accepted o,none) ∧
      Separate (t.accepted o) ∧ (t.accepted o).aux 12 = some (wrapped (handle 1))) ∧
    (o 0 = false → unwrap p root.budget (t.sent o) .mutex =
      some (t.rejected o,some (number 2 .U8)) ∧ Separate (t.rejected o) ∧
      (t.rejected o).aux 9 = none) := by
  have path := h.pair o (fun _ => .fault .invalid)
  have seen := actual h.read
  have eq := Option.some.inj (path.createdOk.before.symm.trans seen.initialized)
  have choice : (t.sent o).aux (optionSlot .mutex) =
      some (.optional (if o 0 then some (wrapped (handle 1)) else none)) := by
    rw [← seen.cursor]
    exact path.allocated
  refine ⟨eq,?_,path.active,path.cursor.trans (by rw [seen.cursor]),?_,?_⟩
  · rw [← eq]
    exact path.stored
  · intro granted
    rw [if_pos granted] at choice
    obtain ⟨ran,sep⟩ := unwrapOk (h.yes o) path.distinct choice rfl (by decide)
      (h.eleven o) (h.ten o) (h.twelve o)
    exact ⟨ran,sep,rfl⟩
  · intro refused
    rw [if_neg (by simp [refused])] at choice
    obtain ⟨ran,sep⟩ := unwrapDenied (h.no o) path.distinct choice (by intro bad; contradiction)
    exact ⟨ran,sep,rfl⟩

#print axioms Window.pair
#print axioms Window.options
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex
