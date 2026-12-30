import HostTypedForkResume
import HostTypedRejoinReady
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Raw.Full
variable {C : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {cfg last : Raw.Config C} {x : System C Raw.Full.Value} {f : Func}
    {s t : Calls.State} {tr : Spawn.Transfer} {h : Rejoin.Handle} {id n : Nat}
    {codes : Codes Raw.Full.Value}

variable {mid : Raw.Config C} {m : Calls.State} {k dst : Nat}

variable {x : System Raw.Window Raw.Full.Value} {cfg mid last : Raw.Config Raw.Window}
    {out : Calls.Good} {fuel : Nat}

variable {parent : Calls.Good} {j : Nat}

/-- The typed installation is bound to the worker's actual entry.
    The two local segments justify the residual parent's owner list.
    Its outstanding aliases must stay separate from the child. -/
theorem reconnected
    (caller : Caller Raw.machine p b x f tr cfg mid last s m t h n k dst)
    (worker : Calls.enter p tr.fid tr.args (leftOver b last) fuel t.input = .success out)
    (apart : Rejoin.Separate t tr) :
    Rejoin.install Raw.machine p last t tr h x.pool.next out =
        some (Rejoin.write t dst out) ∧
    Rejoin.Installed p t tr dst out (Rejoin.write t dst out) ∧
    (Calls.engine.books (Rejoin.write t dst out)).Perm (Calls.engine.books s) := by
  have site := Spawn.checked caller.read
  exact Rejoin.resumed site (Rejoin.parent site caller.early.live caller.late.live)
    apart (Spawn.accounted site worker) caller.join

def Exits {C : Type} (id task : Nat) (v : Raw.Full.Value) (parent child : Calls.Good)
    (z : System C Raw.Full.Value) : Prop :=
  z.pool.stop = .returned v ∧ z.pool.spent = parent.state.ticks ∧
    z.pool.log = [(id,.data child.value),(id,.handle (some task))] ∧
    z.stack id = none ∧ z.stack task = none

theorem completed
    (caller : Caller Raw.machine p b x f tr cfg mid last s m t h n k dst)
    (main : x.pool.current.id = 1) (empty : x.pool.log = [])
    (worker : Calls.enter p tr.fid tr.args (leftOver b last) fuel t.input = .success out)
    (apart : Rejoin.Separate t tr)
    (endRun : Raw.Full.drive Raw.machine Calls.engine p f b j
      (awake p b last out.state.ticks) (Rejoin.write t dst out) = .success parent)
    (code : Codes Raw.Full.Value) :
    Rejoin.Installed p t tr dst out (Rejoin.write t dst out) ∧
    (Calls.engine.books (Rejoin.write t dst out)).Perm (Calls.engine.books s) ∧
    ∃ xs : List (Network.Answer Raw.Full.Value), xs.length = n + 1 + k ∧
      Exits 1 x.pool.next parent.value parent out (run Raw.machine p b code x
        (Replies xs x.pool.next out ++ supply unit parent.value parent.choices)) := by
  obtain ⟨_,install,same⟩ := reconnected caller worker apart
  obtain ⟨_,xs,len,returned⟩ := callerReplay caller worker code
  refine ⟨install,same,xs,len,?_⟩
  have done := resumed returned endRun code
  have high := caller.ready.high
  obtain ⟨who,_,_,_,log,gone,_⟩ := returned
  rw [main] at who
  rw [main,empty] at log
  unfold run at done ⊢
  rw [List.foldl_append,done]
  unfold run at who log gone
  simp [Exits,finished,finish,who,log,gone,Nat.ne_of_gt high]

#print axioms reconnected
#print axioms completed
end Makoto.S1.Cooperative.Network.Typed.Fork
