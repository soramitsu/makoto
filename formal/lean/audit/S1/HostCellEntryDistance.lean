import HostCellEntryRank

/-! Before transfer the ordinary fuel pays for every transition,
    including the switch itself. Afterwards the sum of live thread
    allowances decreases under every actual scheduler transition. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

namespace Dispatch
namespace Rules

open HostReserve.VC (Input actual boot)

variable {input : HostReserve.VC.Input} {inv : Contract obs} {rest : Driver obs}
  {tags : WorkerTags}

variable {rates : Nat → Nat}

open Tasks.Bound (spends ranked finishes)

open Mutex.Accept.Joined (Path prepend)
open Tasks.Bound (remaining initialCost decreases)

variable [Meaning] {x y : Phase obs}

def distance (b : Raw.Budget) (rates : Nat → Nat) (q : Node obs) : Phase obs → Nat
  | .core n .. => n + price b rates q
  | .jobs out => remaining (price b rates) out
  | .refused => 0

def Downs (p : Schema.Program) (a : HostBox.Request obs) (inv : Contract obs)
    (rest : Driver obs) (rates : Nat → Nat) : Prop :=
  ranked (machine p a.budget a.oracle rest) (spec inv p a.budget) (price a.budget rates)

theorem descent (h : Opening p a q f c t) (safe : Scheduled p a inv rest tags f q)
    (cheap : Downs p a inv rest rates) (reach : Reach p f a rest (origin a f c t) x)
    (go : Step p f a rest x y) :
    distance a.budget rates q y < distance a.budget rates q x := by
  have track := h.trail reach
  cases go with
  | spent => exact absurd track.1 (by simp [seek])
  | jobs move => exact decreases cheap (safe _ track).1 move
  | @core n z u =>
    have hit := track.1
    rw [unroll] at hit
    cases hop : one p f a z u with
    | refused => rw [hop] at hit; contradiction
    | more => simp only [liftHop,distance]; omega
    | switchAt r =>
      rw [hop] at hit
      have same : r = q := Option.some.inj hit
      simp only [liftHop,same,distance,initialCost]
      omega

#print axioms descent

end Rules

end Dispatch

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
