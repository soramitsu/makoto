import HostProjectedClockReplay

/-! When there is no reserve declaration the projected engine
    also agrees with every failure of the original interpreter. Include
    resource exhaustion and the handoff to the task scheduler. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Projection
open Schema HostLive HostReserve
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C : Type} {obs : Machine.Obs} {cur : Raw.Cursor C}
    {p : Schema.Program} {f : Func} {b : Raw.Budget}
    {a : HostBox.Request obs} {out : Output obs} {log : Result Raw.Window obs}
    {codes : Codes Raw.Full.Value} {seed : Seed} {bs : List UInt8}
    {oracle : HostBox.Oracle} {s : HostBox.Memory obs} {op : StmtKind}
    {n : Nat} {q : Raw.Config C}

def absent (p : Schema.Program) : Bool :=
  p.fns.all fun f => match f.intrinsic with
  | some (.Heap .VecTryReserve) => false
  | _ => true

theorem unmarked (noneAt : absent p = true) : HostReserve.marked p op = false := by
  unfold HostReserve.marked
  split <;> try rfl
  rename_i dst i args ghosts
  cases hit : p.fns[i]? with
  | none => rfl
  | some g =>
    have clear := List.all_eq_true.mp noneAt g (List.mem_of_getElem? hit)
    simp only [Option.bind_some]
    split <;> try rfl
    rename_i eq
    rw [eq] at clear
    contradiction

theorem effect {stack : Raw.Spine C} (noneAt : absent p = true) :
    Raw.Full.effectAt cur (Projected.engine obs oracle) p f s stack =
      Raw.Full.effectAt cur (HostReserve.engine obs oracle) p f s stack := by
  cases stack with
  | nil => rfl
  | cons h _ =>
    cases h with
    | loop _ st _ => cases st <;> rfl
    | block x =>
      simp only [Raw.Full.effectAt]
      cases cur.fetch x with
      | none => rfl
      | some pair =>
        change Projected.perform oracle p s pair.1.kind = HostReserve.perform oracle p s pair.1.kind
        simp [Projected.perform,unmarked noneAt]

theorem drive (noneAt : absent p = true) :
    Raw.Full.drive cur (Projected.engine obs oracle) p f b n q s =
      Raw.Full.drive cur (HostReserve.engine obs oracle) p f b n q s := by
  induction n generalizing q s with
  | zero => rfl
  | succ n ih =>
    rw [Raw.Full.drive,Raw.Full.drive]
    simp only [effect noneAt,ih]
    rfl

theorem same (noneAt : absent p = true) :
    Projected.enter p a = HostReserve.enter p a := by
  simp only [Projected.enter,HostReserve.enter,drive noneAt]
  rfl

theorem machine (noneAt : absent p = true) :
    launch Raw.machine p a codes seed = Clock.launch Raw.machine p a codes seed := by
  apply Option.ext
  intro log
  rw [Projection.launchIff,Clock.launchIff,same noneAt]

#print axioms machine
#print axioms unmarked
#print axioms effect
#print axioms drive
#print axioms same
end Makoto.S1.Cooperative.Network.Typed.Clock.Projection
