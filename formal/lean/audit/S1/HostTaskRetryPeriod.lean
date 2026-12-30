import HostTaskRetryCycle

/-! The empty loop head costs one tick. After a checked continue
    the stack and every saved frame are unchanged, so any finite
    number of the same control paths may be concatenated. -/
namespace Makoto.S1.Raw.Retry
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Budget} {c : Config Window} {l : Loop}
    {xs : List Window} {k : Spine Window} {t cost : Nat} {ds : List Advice}


def cycle (ds : List Advice) : List Advice := {} :: {} :: {condition := true} :: ds

def repeatPath (ds : List Advice) : Nat → List Advice
  | 0 => []
  | n+1 => cycle ds ++ repeatPath ds n

theorem once (empty : l.head = []) (ok : scan p ds [machine.start l.body] = some cost)
    (paid : t+(cost+1) ≤ b.steps) (c : Config Window) (k : Spine Window) :
    run machine p b (top c l k t) (cycle ds) = (.running,top c l k (t+(cost+1))) := by
  have room : ¬ b.steps < t+1 := by omega
  have go := scanRun ok (t := t+1) (b := b) (by omega) c l k
  rw [show t+1+cost = t+(cost+1) by omega] at go
  unfold cycle
  rw [run]
  simp only [top,atStack,step,dispatch,phaseStep,room,ite_false,empty,moving,Config.set,
    continuing,ite_true]
  exact go

theorem many (empty : l.head = []) (ok : scan p ds [machine.start l.body] = some cost)
    (n : Nat) (paid : t+n*(cost+1) ≤ b.steps) (c : Config Window) (k : Spine Window) :
    run machine p b (top c l k t) (repeatPath ds n) =
      (.running,top c l k (t+n*(cost+1))) := by
  induction n generalizing t with
  | zero => simp [repeatPath,run]
  | succ n ih =>
    rw [Nat.succ_mul] at paid ⊢
    rw [repeatPath,splice,once empty ok (by omega) c k]
    have go := ih (t := t+(cost+1)) (by omega)
    rw [show t+(cost+1)+n*(cost+1) = t+(n*(cost+1)+(cost+1)) by omega] at go
    exact go

theorem nextLimit (empty : l.head = []) (ok : scan p ds [machine.start l.body] = some cost)
    (n : Nat) (limit : t+n*(cost+1) = b.steps) (c : Config Window) (k : Spine Window)
    (xs : List Advice) :
    run machine p b (top c l k t) (repeatPath ds n ++ ({}::xs)) =
      (.abort .steps,top c l k (b.steps+1)) := by
  rw [splice,many empty ok n (Nat.le_of_eq limit) c k,limit]
  change run machine p b (top c l k b.steps) ({} :: xs) = _
  rw [run]
  simp [top,atStack,step,dispatch,phaseStep,stop,continuing]

#print axioms once
#print axioms many
#print axioms nextLimit
end Makoto.S1.Raw.Retry
