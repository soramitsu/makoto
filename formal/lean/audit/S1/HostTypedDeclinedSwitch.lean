import HostTypedSpawnDenied
import HostTypedForkBetween
import HostTypedFloor

/-! On refusal the scheduler never produces a task identity. Decode the
    actual option match, including the type of the unused binding on
    the successful arm, and execute only the None arm. -/
namespace Makoto.S1.Cooperative.Network.Typed.Declined
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {C : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {cfg mid : Raw.Config C} {x : System C Raw.Full.Value} {f : Func}
    {s m : Calls.State} {tr : Spawn.Transfer} {slot n j : Nat} {grant : Bool}
    {codes : Codes Raw.Full.Value}


def switchSlot (cur : Raw.Cursor C) (p : Schema.Program) (q : Raw.Config C)
    (s : Calls.State) (tr : Spawn.Transfer) : Option Nat := do
  guard (Rejoin.aligned q s tr && Calls.shape p s)
  let f ← p.fns[s.live.fid]?
  let .block block :: _ := q.live.stack | none
  let (stmt,_) ← cur.fetch block
  let .Switch (.Move src) [⟨.Bind 1 [some slot],_⟩,⟨.None,_⟩] := stmt.kind | none
  guard (src == tr.dst && Rejoin.handleSlots f s tr slot)
  return slot

def next (cur : Raw.Cursor C) (p : Schema.Program) (b : Raw.Budget) (q : Raw.Config C) :=
  (Raw.step cur p b {arm := 1} q).state

def noneArm : Network.Answer Raw.Full.Value := encode unit {arm := 1}

structure Match (cur : Raw.Cursor C) (p : Schema.Program) (q : Raw.Config C)
    (m : Calls.State) (tr : Spawn.Transfer) (slot : Nat) : Prop where
  owner : Rejoin.Aligned q m tr
  shape : Calls.shape p m = true
  slots : ∃ f, p.fns[m.live.fid]? = some f ∧ Rejoin.Handles f m tr slot
  fetch : ∃ block tail after site span yes no, q.live.stack = .block block :: tail ∧
    cur.fetch block = some (⟨.Switch (.Move tr.dst)
      [⟨.Bind 1 [some slot],yes⟩,⟨.None,no⟩],site,span⟩,after)
  command : Network.command cur p q = .ordinary

theorem matched (ok : switchSlot cur p mid m tr = some slot) :
    Match cur p mid m tr slot := by
  simp only [switchSlot,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true] at ok
  obtain ⟨_,⟨frames,shape⟩,g,fn,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i block tail top
  simp only [Option.bind_eq_some_iff] at ok
  obtain ⟨⟨⟨kind,site,span⟩,after⟩,hit,ok⟩ := ok
  dsimp only at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
    beq_iff_eq] at ok
  obtain ⟨_,⟨rfl,valid⟩,rfl⟩ := ok
  exact ⟨Rejoin.matched frames,shape,⟨g,fn,Rejoin.locations valid⟩,
    ⟨block,tail,after,site,span,_,_,top,hit⟩,by simp [Network.command,top,hit,decode]⟩

theorem arm (choice : switchSlot cur p mid m tr = some slot)
    (room : mid.ticks + 1 ≤ b.steps) :
    (Raw.step cur p b {arm := 1} mid).status = .running ∧
    (next cur p b mid).ticks = mid.ticks + 1 ∧
    ∃ block tail after site span yes no, mid.live.stack = .block block :: tail ∧
      cur.fetch block = some (⟨.Switch (.Move tr.dst)
        [⟨.Bind 1 [some slot],yes⟩,⟨.None,no⟩],site,span⟩,after) ∧
      (next cur p b mid).live.stack = .block (cur.start no) :: .block after :: tail := by
  obtain ⟨c,tail,r,site,span,yes,no,stack,hit⟩ := (matched choice).fetch
  refine ⟨?_,?_,c,tail,r,site,span,yes,no,stack,hit,?_⟩ <;>
    simp [next,Raw.step,Raw.dispatch,stack,Raw.fetch,hit,Raw.locking,Raw.plan,Raw.act,
      Raw.moving,Raw.Config.set,Nat.not_lt.mpr room]

#print axioms matched
#print axioms arm
end Makoto.S1.Cooperative.Network.Typed.Declined
