import HostMixedThreshold

/-! For renewable service, two candidate states cover every entry
    ceiling. Select the checked suffix or original handoff by the exact
    threshold. The actual oracle, changed successor and all intervening
    scheduling choices stay in force. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8192


namespace Startup.Offset
open HostReserve.VC.Package.Echo.Parent (root emptyObs)
open Tasks.Transport (Agrees action)
variable {p : Schema.Program} {f : Func} {bs : List UInt8} {b : Raw.Budget}
    {q u : Mutex.Start} {k n : Nat} {o : Heap.Oracle} {m d : Mutex.Machine}
    {a : HostBox.Request emptyObs} {s : Clock.Setup} {worker : Raw.Budget}


namespace Answers
variable {r : Mutex.Table} {o u : Heap.Oracle} {i tag : Nat} {w : Wrap}
    {start x z : PoolState emptyObs} {rest : Mutex.Machine}


variable {minimum slice steps : Nat}

def From (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle)
    (rest : Mutex.Machine) (q : Mutex.Start) (steps : Nat) (cut : PoolState emptyObs) : Prop :=
  ∀ u r i tag v w, Common p b o u rest (Tasks.initial 10 q) (.running r) →
    Tasks.Reachable rest cut (.running r) →
    r.tasks.read i = some (.live tag v) → Source v w → wrapper p b v = some w →
    u v.data.next ≠ o v.data.next →
    (r.tasks.next = 2 → finished p b o rest v w = false) →
      due (machine p b u rest) steps r i tag (Constructor.result p b v w u)

def Window (p : Schema.Program) (a : HostBox.Request emptyObs)
    (rest : Mutex.Machine) (q : Mutex.Start) (steps i : Nat) : Prop :=
  let cap := threshold p a.budget.depth a.oracle rest steps (Clock.pool q) q
  let after := advance rest steps (Clock.pool q) q
  let cut := if permits i cap then after else Tasks.initial 10 q
  From p (recap a i).budget a.oracle rest q steps cut

theorem clock (pos : 0 < slice) (n i minimum : Nat) (p : Schema.Program)
    (a : HostBox.Request emptyObs) (worker : Raw.Budget) (r : Mutex.Table) (q : Mutex.Start) :
    let rest := Clock.renew p a minimum slice worker
    scan p (recap a i).budget a.oracle rest n r q =
      permits i (threshold p a.budget.depth a.oracle rest n r q) :=
  criterion (Clock.activeEntry pos i minimum p a worker) n r q

theorem window (pos : 0 < slice) (q : Mutex.Start) (steps : Nat) :
    let rest := Clock.renew p a minimum slice worker
    Later p (recap a i).budget a.oracle rest q steps ↔ Window p a rest q steps i := by
  let m := Clock.renew p a minimum slice worker
  have stable := Clock.activeEntry pos i minimum p a worker
  have cap := clock pos steps i minimum p a worker (Clock.pool q) q
  dsimp only at cap
  have eq : advance (machine p (recap a i).budget a.oracle m)
      (length p (recap a i).budget a.oracle m q steps) (Clock.pool q) q =
    if permits i (threshold p a.budget.depth a.oracle m steps (Clock.pool q) q)
    then advance m steps (Clock.pool q) q else Tasks.initial 10 q := by
    unfold length
    unfold m
    rw [cap,stable]
    split <;> rfl
  unfold Later Window From
  dsimp only
  rw [eq,stable]

theorem noReader {depth : Nat} (paid : threshold p depth o rest steps (Clock.pool q) q = none)
    (clean : ∀ r, Tasks.Reachable rest (advance rest steps (Clock.pool q) q) (.running r) →
      ∀ i tag v, r.tasks.read i = some (.live tag v) → ∀ w, ¬ Source v w)
    (a : HostBox.Request emptyObs) (same : a.oracle = o) (deep : a.budget.depth = depth) :
    Window p a rest q steps i := by
  unfold Window
  dsimp only
  rw [same,deep,paid]
  intro u t j tag v w _ path live source
  exact False.elim (clean t path j tag v live w source)

#print axioms clock
#print axioms window
#print axioms noReader
end Answers
end Startup.Offset
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
