import HostTypedForkAwake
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

def Replies (xs : List (Network.Answer Raw.Full.Value)) (id : Nat) (out : Calls.Good) :=
  request true :: (xs ++ consume id :: supply unit out.value out.choices)

theorem callerReplay
    (caller : Caller Raw.machine p b x f tr cfg mid last s m t h n k dst)
    (worker : Calls.enter p tr.fid tr.args (leftOver b last) fuel t.input = .success out)
    (code : Codes Raw.Full.Value) :
    Spawn.Accounted p s tr out ∧ ∃ xs : List (Network.Answer Raw.Full.Value),
      xs.length = n + 1 + k ∧
      AtReturn x p b last out (run Raw.machine p b code x (Replies xs x.pool.next out)) := by
  have site := Spawn.checked caller.read
  obtain ⟨xs,len,path,time⟩ := callerPath caller code
  refine ⟨Spawn.accounted site worker,xs,len,awakeAt path site.command time ?_⟩
  apply pathResult (args := tr.args) (fuel := fuel) (input := t.input) path site.command
  rw [balance,time]
  exact worker

theorem resumed {z : System Raw.Window Raw.Full.Value}
    {u : Calls.State} {endAt : Calls.Good} {j : Nat}
    (returned : AtReturn x p b last out z)
    (endRun : Raw.Full.drive Raw.machine Calls.engine p f b j
      (awake p b last out.state.ticks) u = .success endAt)
    (code : Codes Raw.Full.Value) :
    run Raw.machine p b code z (supply unit endAt.value endAt.choices) =
      finished code z.pool z.stack endAt.value endAt.state.ticks := by
  obtain ⟨_,live,_,_,_,_,q,hit,same⟩ := returned
  have segmentDone := segment Calls.lawful (plain _ _ _) endRun code z.pool z.stack unit live
  have ne := (playback Calls.lawful (plain _ _ _) endRun code z.pool.seed unit).1
  have nonempty : supply unit endAt.value endAt.choices ≠ [] := by
    intro empty
    have len := supplyLength unit endAt.value endAt.choices
    rw [empty] at len
    exact ne (List.length_eq_zero_iff.mp len.symm)
  rw [resume code _ nonempty live hit,same]
  exact segmentDone

#print axioms callerReplay
#print axioms resumed
end Makoto.S1.Cooperative.Network.Typed.Fork
