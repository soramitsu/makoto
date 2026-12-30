import HostTaskClockPositive
import HostMixedProgress

/-! Remove the forced constructor selections from the actual
    result judgment. Below the handoff no scheduler proof is needed.
    At the deadline require progress at the first pool. For every
    larger clock start the obligation at the published pool. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
variable {q : Mutex.Start} {d : Request} {x : Wrap} {rest : Mutex.Machine}

open Transcript.Startup (After JobSafe job)
open Mutex.Accept.Choices (Forced)
variable [Meaning] {r : Mutex.Table}

def safeFrom (p : Schema.Program) (n : Nat) (rest : Mutex.Machine) (r : Mutex.Table) :=
  let m := runningAt p n rest
  After m (.running r) (JobSafe m)

def suffix (p : Schema.Program) (q : Mutex.Start) (d : Request) (x : Wrap)
    (n : Nat) (rest : Mutex.Machine) : Prop :=
  if n ≤ 28 then True
  else if n = 29 then safeFrom p n rest (firstRow p q d)
  else safeFrom p n rest ((firstRow p q d).resume 1 10 (publishedAt p q d x))

theorem Cut.shifted (h : Cut bs p q d) (room : 28 < n)
    (slot : p.fns[10]? = some f) (out : f.ensures = [])
    (forced : Forced (runningAt p n rest) (pool q) i (.running r)) :
    Coverage.Result p (atClock n) f rest true (Dispatch.read bs (atClock n)) ↔
    safeFrom p n rest r := by
  obtain ⟨g,c,t,opening⟩ := h.opened
  have found : p.fns[10]? = some g := opening.function
  cases Option.some.inj (found.symm.trans slot)
  have start := recapped (m := n) opening (by rw [h.atSite.1];exact room)
  rw [h.later room]
  have good : Service.Correct p (atClock n) f rest (.handoff q) ↔
      After (runningAt p n rest) (.running (pool q)) (job p f (atClock n) rest) :=
    Transcript.Startup.exactly start
  have skip := Transcript.Startup.shift (good := job p f (atClock n) rest) forced
    (fun _ _ step => Transcript.Startup.continues step)
  constructor
  · intro accepted z path
    have later := skip.mp (good.mp accepted.1)
    exact (Transcript.Startup.progress (p := p) (a := atClock n) (rest := rest) out).mp (later z path)
  · intro safe
    refine ⟨good.mpr (skip.mpr ?_),fun bad => False.elim (by contradiction)⟩
    intro z path
    exact (Transcript.Startup.progress (p := p) (a := atClock n) (rest := rest) out).mpr (safe z path)

theorem Cut.resultIff (h : Cut bs p q d)
    (packed : wrapper p (extraTick input.budget) (after p q d) = some x)
    (slot : p.fns[10]? = some f) (out : f.ensures = [])
    (n : Nat) (rest : Mutex.Machine) :
    Coverage.Result p (atClock n) f rest true (Dispatch.read bs (atClock n)) ↔
    suffix p q d x n rest := by
  unfold suffix
  split
  · rename_i short
    obtain ⟨j,ticks,stopped⟩ := h.before short
    rw [stopped]
    exact ⟨fun _ => trivial,fun _ => ⟨rfl,rfl⟩⟩
  have room : 28 < n := by omega
  have first := h.firstForced room rest
  split
  · exact h.shifted room slot out (.step .start first)
  · have second := h.secondForced packed (n := n) (by omega) rest
    exact h.shifted room slot out (.step (.step .start first) second)


#print axioms Cut.shifted
#print axioms Cut.resultIff
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
