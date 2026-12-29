import HostCellContinuousFire

/-! Derive the lock decision from the live cell and the host execution.
    No caller-supplied callback receipt or proposed write is accepted. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

open Nested.After.PostCount (allowance)
open EchoLock (stats)
open EchoLock.Record (recValue)
open Tasks.Selection (readCell select Permitted)

def applyAt (p : Schema.Program) (total : Raw.Budget) (n : Nat) (a : Table) (i : Nat) :
    Option Table := do
  let .live t w ← a.tasks.read i | none
  let d ← inspect p total n w
  let old ← readCell a d.request.id .mutex 2
  guard (EchoLock.statsValue old)
  let .ok (value,cost) := pay p (allowance total d.node) d.request old | none
  let ticks ← Calls.word cost
  return publish a i t d value ticks

variable {p : Schema.Program} {total : Raw.Budget} {n : Nat} {w : Start} {d : Lock}
    {r s : Int} {i t : Nat} {a u : Table} {bs : List UInt8}

structure Applied (p : Schema.Program) (total : Raw.Budget) (n : Nat) (a u : Table)
    (i t : Nat) (w : Start) (d : Lock) : Prop where
  live : a.tasks.read i = some (.live t w)
  checked : inspect p total n w = some d
  path : Reached p total n w d
  step : Tasks.Step (driver p total n) (.running a) (.running u)
  unique : ∀ out, Choices.Chosen (driver p total n) a i out ↔ out = .running u
  admitted : ∃ choice, Permitted (driver p total n) a i choice ∧ select (driver p total n) a i choice = some u
  recorded : ∃ r s x y ticks,
    let new := recValue r s x y
    a.cells.read d.request.id = some ⟨.mutex,2,stats r s⟩ ∧
    d.request.got = EchoLock.Record.word x ∧ d.request.put = EchoLock.Record.word y ∧
    Update p total d (stats r s) new ticks ∧
    u.cells.read d.request.id = some ⟨.mutex,2,new⟩ ∧
    u.tasks.read i = some (.live t (back d ticks))
  cells : ∀ j, j ≠ d.request.id → u.cells.read j = a.cells.read j
  tasks : ∀ j, j ≠ i → u.tasks.read j = a.tasks.read j

theorem executes (live : a.tasks.read i = some (.live t w))
    (check : inspect p total n w = some d) (old : a.cells.read d.request.id = some ⟨.mutex,2,stats r s⟩)
    (valid : EchoLock.statsValue (stats r s) = true) :
    ∃ u, applyAt p total n a i = some u ∧ Applied p total n a u i t w d := by
  obtain ⟨x,y,ticks,got,put,update,step,unique,new,next,cells,tasks⟩ :=
    selected (m := driver p total n) rfl check live old valid
  refine ⟨_,?_,live,check,reached check,step,unique,Tasks.Selection.selected_iff.mpr
    ((unique _).mpr rfl),⟨r,s,x,y,ticks,old,got,put,update,new,next⟩,cells,tasks⟩
  simp [applyAt,live,check,Tasks.Selection.readCell_iff.mpr old,valid,update.paid,report,number,Calls.word]
  rfl

theorem applied (ok : applyAt p total n a i = some u) :
    ∃ t w d, Applied p total n a u i t w d := by
  have full := ok
  simp only [applyAt,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,live,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i t w
  simp only [Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨d,check,v,cell,_,valid,_⟩ := ok
  have old := Tasks.Selection.readCell_iff.mp cell
  have shaped : ∃ r s, v = stats r s := by
    unfold EchoLock.statsValue at valid
    split at valid <;> try contradiction
    exact ⟨_,_,rfl⟩
  obtain ⟨r,s,rfl⟩ := shaped
  obtain ⟨next,done,proof⟩ := executes live check old valid
  cases Option.some.inj (full.symm.trans done)
  exact ⟨t,w,d,proof⟩

#print axioms executes
#print axioms applied

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
