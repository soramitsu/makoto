import HostTaskClockRegistered
import HostTaskRoundForced

/-! One more tick lets the sole parent publish the same option
    and spend one allocation decision on every larger run. Both
    scheduler moves are forced for every residual driver. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
variable {q : Mutex.Start} {d : Request} {x : Wrap} {rest : Mutex.Machine}

open Mutex.Accept.Choices (Forced Unique Solo)
abbrev runningAt (p : Schema.Program) (n : Nat) (rest : Mutex.Machine) :=
  machine p (atClock n).budget grant rest

def publishedAt (p : Schema.Program) (q : Mutex.Start) (d : Request) (x : Wrap) :=
  result p (extraTick input.budget) (after p q d) x grant

theorem Cut.firstForced (h : Cut bs p q d) (room : 28 < n) (rest : Mutex.Machine) :
    Unique (runningAt p n rest) (pool q) (.running (firstRow p q d)) := by
  obtain ⟨made,same⟩ := h.stable room
  have alloc : (runningAt p n rest).dispatch q =
      .newCell d.cell (registered p (atClock n).budget q d) := by
    simp only [runningAt,machine,driver,made]
  have initial : Solo (pool q) q := Rounds.soloFirst q
  have step := initial.allocate alloc
  have id : (pool q).cells.next = 1 := rfl
  rw [id,same] at step
  exact step

theorem Cut.formed (h : Cut bs p q d)
    (packed : wrapper p (extraTick input.budget) (after p q d) = some x)
    (time : 29 < n) (rest : Mutex.Machine) :
    Constructor.Pair p (atClock n).budget (runningAt p n rest) (pool q) 1 10 q d x grant := by
  obtain ⟨made,same⟩ := h.stable (n := n) (by omega)
  refine paired (r := pool q) (i := 1) (t := 10) rfl (Tasks.Table.valid_empty _) h.apart made ?_ (h.source packed) grant rest
  have id : (pool q).cells.next = 1 := rfl
  rw [id,same]
  exact (h.repeatWrap packed time).1

theorem Cut.secondForced (h : Cut bs p q d)
    (packed : wrapper p (extraTick input.budget) (after p q d) = some x)
    (time : 29 < n) (rest : Mutex.Machine) :
    Unique (runningAt p n rest) (firstRow p q d)
      (.running ((firstRow p q d).resume 1 10 (publishedAt p q d x))) := by
  obtain ⟨same,reply⟩ := h.repeatWrap packed time
  have pub : (runningAt p n rest).dispatch (after p q d) = .next (publishedAt p q d x) := by
    simp only [runningAt,machine,driver,exclusive (verified same),fallback,same,reply,publishedAt]
  have active : Solo (firstRow p q d) (after p q d) :=
    (Rounds.soloFirst q).resume (after p q d)
  exact active.go pub

theorem Cut.publicationWindow (h : Cut bs p q d) :
    ∃ x, wrapper p (extraTick input.budget) (after p q d) = some x ∧
      x.src = d.atSite.dst ∧ (publishedAt p q d x).ctrl.ticks = 30 ∧
      (publishedAt p q d x).data.next = q.data.next+1 ∧
      ∀ n, 29 < n → ∀ rest, Dispatch.read bs (atClock n) = .handoff q ∧
        Forced (runningAt p n rest) (pool q) 2
          (.running ((firstRow p q d).resume 1 10 (publishedAt p q d x))) := by
  obtain ⟨x,packed⟩ := Option.isSome_iff_exists.mp
    (show (wrapper p (extraTick input.budget) (after p q d)).isSome = true from h.extra)
  have site := (h.formed packed (n := 30) (by decide) (Rounds.workerTail p packet root.budget)).tick
  have id : (pool q).cells.next = 1 := rfl
  rw [id,(h.stable (n := 30) (by decide)).2,h.atSite.1] at site
  refine ⟨x,packed,h.source packed,site,rfl,?_⟩
  intro n time rest
  exact ⟨h.later (by omega),.step (.step .start (h.firstForced (by omega) rest))
    (h.secondForced packed time rest)⟩


#print axioms Cut.firstForced
#print axioms Cut.formed
#print axioms Cut.secondForced
#print axioms Cut.publicationWindow
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
