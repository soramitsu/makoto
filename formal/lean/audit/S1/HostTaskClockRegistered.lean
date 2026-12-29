import HostTaskClockWindow
import HostTaskClockPair

/-! The one-cell pool at tick 29 is common to every run with
    enough room for the mutex call. Its only raw handle determines the
    source slot of the next operation, even before the wrapper runs. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
variable {q : Mutex.Start} {d : Request} {x : Wrap} {rest : Mutex.Machine}

def firstRow (p : Schema.Program) (q : Mutex.Start) (d : Request) :=
  update p input.budget q d (pool q) 1 10

theorem Cut.blank (h : Cut bs p q d) : q.aux = fun _ => none := by
  obtain ⟨_,_,_,opening⟩ := h.opened
  exact funext opening.arrived.1.blank

theorem Cut.apart (h : Cut bs p q d) : Separate q := by
  intro i v
  rw [h.blank] at v
  contradiction

theorem Cut.stable (h : Cut bs p q d) (room : 28 < n) :
    make p (atClock n).budget q = some d ∧
    registered p (atClock n).budget q d 1 = after p q d := by
  have early : q.ctrl.ticks < input.budget.steps := by rw [h.atSite.1];decide
  have later : q.ctrl.ticks < (atClock n).budget.steps := by rw [h.atSite.1];exact room
  obtain ⟨same,reg⟩ := sameMake early later rfl p d 1
  exact ⟨same.trans h.request,reg⟩

theorem Cut.issuedAt (h : Cut bs p q d) (room : 28 < n) (rest : Mutex.Machine) :
    Issued p (atClock n).budget (machine p (atClock n).budget grant rest)
      (pool q) 1 10 q d (firstRow p q d) := by
  obtain ⟨made,same⟩ := h.stable room
  have live : (pool q).tasks.read 1 = some (.live 10 q) := rfl
  have initial : Registry p (pool q) := Tasks.Table.valid_empty _
  have eq : update p (atClock n).budget q d (pool q) 1 10 = firstRow p q d := by
    unfold firstRow update
    have id : (pool q).cells.next = 1 := rfl
    rw [id,same]
    rfl
  rw [← eq]
  exact issued live initial h.apart made (fallback p (atClock n).budget grant rest)

theorem Cut.source (h : Cut bs p q d)
    (packed : wrapper p b (after p q d) = some x) : x.src = d.atSite.dst := by
  have prior := (verified packed).prior
  by_cases ne : x.src = d.atSite.dst
  · exact ne
  simp [after,registered,setSlot,ne,h.blank] at prior

theorem Cut.repeatWrap (h : Cut bs p q d)
    (packed : wrapper p (extraTick input.budget) (after p q d) = some x)
    (time : 29 < n) :
    wrapper p (atClock n).budget (after p q d) = some x ∧
    result p (atClock n).budget (after p q d) x grant =
      result p (extraTick input.budget) (after p q d) x grant := by
  have early : (after p q d).ctrl.ticks < (extraTick input.budget).steps := by
    rw [h.spent.1];decide
  have later : (after p q d).ctrl.ticks < (atClock n).budget.steps := by
    rw [h.spent.1];exact time
  obtain ⟨same,reply⟩ := sameWrapper early later rfl p x grant
  exact ⟨same.trans packed,reply⟩


#print axioms Cut.blank
#print axioms Cut.apart
#print axioms Cut.stable
#print axioms Cut.issuedAt
#print axioms Cut.source
#print axioms Cut.repeatWrap
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
