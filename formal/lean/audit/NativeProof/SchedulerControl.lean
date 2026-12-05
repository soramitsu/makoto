import audit.NativeProof.SchedulerSource
import audit.NativeProof.Worklist

namespace NativeProof.Scheduler
open SchedulerSource Worklist

def visits (i : Nat) (parents : List Nat) := if visitSelf then i :: parents else parents
def polarity (b : Bool) := if recordPolarity then b else !b
def continues (ok : Bool) := if propagateOnSuccess then ok else !ok
def stepLimit (after : Nat) : Bool := if allowLastStep then decide (maxSteps < after) else decide (maxSteps ≤ after)
def alternatives (one other : α) (tail : List α) := if keepAlternative then one :: other :: tail else one :: tail
def appendTerminal (xs : List α) (x : α) := if keepTerminal then xs ++ [x] else xs

/-- The Rust harness observes queue append order using actual assign and
propagate with abstract ports. Up to three writes and one split are representable.
The changed queue is popped from its back. Splits are taken in FIFO order. -/
def queueEffects (s : Known Nat) (g : Gate Nat) : List Nat × Bool :=
  let code := (queues[g.op.ctorIdx * 5 + (aliases g.ids).ctorIdx]!).getD (pack (g.ids.map s)) 0
  let writes := code / 2
  let ports := [writes % 4, (writes / 4) % 4, (writes / 16) % 4]
  let changed := ports.filterMap fun d => match d with
    | 1 => some g.ids.root | 2 => some g.ids.left | 3 => some g.ids.right | _ => none
  (changed.reverse, code % 2 == 1)

end NativeProof.Scheduler
