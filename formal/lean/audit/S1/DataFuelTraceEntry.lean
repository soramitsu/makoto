import DataFuelTrace

/-! At the canonical byte entry a return, a driver limit, a depth
    limit or a step limit has the same site, timing and value. The
    ordinary history acquires the unmodified world, tape, cursor and
    initial stock at each point. An invalid call is outside the rule. -/
namespace Makoto.S1.HostReserve.Bridge.Stream
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

variable {obs : Obs} {p : Schema.Program} {bytes : List UInt8}
  {a : HostBox.Request obs} {out : Calls.Good}

def stock (p : Schema.Program) (a : HostBox.Request obs) : List Nat :=
  match p.fns[a.fid]? with
  | none => []
  | some f =>
    match Calls.prepare p f a.args with
    | none => []
    | some store => (HostBox.start a f store).stock

def run (bytes : List UInt8) (a : HostBox.Request obs) : Calls.Result :=
  Calls.streamedEntry bytes a.fid a.args a.budget a.fuel a.input

theorem entry (read : Raw.Full.Goal.Subset.readCore bytes = some p)
    (decl : Machine.VC.NoHostBodies p = true) (alloc : declarations p = true)
    (ok : admit (run bytes a)) :
    HostReserve.entry bytes a =
      liftResult a.next (stock p a) (image a.world a.tape (run bytes a)) := by
  have parsed : Raw.decodeAll bytes = some p := by
    rwa [← Raw.Full.Goal.Subset.readExact]
  simp only [HostReserve.entry,parsed,HostReserve.enter,run,Calls.streamedEntry,
    read,Calls.enter] at ok ⊢
  by_cases short : a.budget.depth = 0
  · simp only [short,if_true]
    rfl
  simp only [short,if_false] at ok ⊢
  cases idx : p.fns[a.fid]? with
  | none => rfl
  | some f =>
    cases start : Raw.beginAt Raw.machine p a.fid with
    | none => rfl
    | some c =>
      dsimp only
      cases pre : Calls.prepare p f a.args with
      | none => rfl
      | some store =>
        simp only [idx,start,pre] at ok
        rw [stock,idx]
        simp only [pre]
        exact reserve decl alloc ok a.oracle a.next _

def memory (p : Schema.Program) (a : HostBox.Request obs) (s : Calls.State) :
    HostBox.Memory obs := add a.next (stock p a) (attach a.world a.tape s)

theorem success (read : Raw.Full.Goal.Subset.readCore bytes = some p)
    (decl : Machine.VC.NoHostBodies p = true) (alloc : declarations p = true)
    (ok : run bytes a = .success out) :
    HostReserve.entry bytes a = .success
      ⟨out.state,memory p a out.memory,out.value,out.choices,out.history.map (memory p a)⟩ := by
  have accepted : admit (run bytes a) := by
    rw [ok]
    trivial
  rw [entry read decl alloc accepted,ok]
  simp only [image,liftResult,List.map_map]
  rfl

theorem cut {site ticks : Nat} (read : Raw.Full.Goal.Subset.readCore bytes = some p)
    (decl : Machine.VC.NoHostBodies p = true) (alloc : declarations p = true)
    (ok : run bytes a = .rejected .limit site ticks) :
    HostReserve.entry bytes a = .rejected .limit site ticks := by
  have accepted : admit (run bytes a) := by
    rw [ok]
    rfl
  rw [entry read decl alloc accepted,ok]
  rfl

#print axioms entry
#print axioms success
#print axioms cut
end Makoto.S1.HostReserve.Bridge.Stream
