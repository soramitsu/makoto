import WindowsLaunchTape

/-! Observe an actual host invocation on the checked Core. Require a
    single schedule, the complete task order, no allocation draws and
    exactly the typed return and elapsed ticks of that invocation. -/
namespace Makoto.S1.Cooperative.Network.Typed.LaunchTape
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : HostBox.Obs}

abbrev Result (obs : HostBox.Obs) :=
  Raw.Full.Answer Raw.Window (HostBox.Memory obs) Raw.Full.Value

def answers (out : Result obs) := supply Raw.Full.unit out.value out.choices

def observed (out : Result obs) (z : Draws.Leaf Raw.Window Raw.Full.Value) : Bool :=
  match z.state.pool.stop, z.rest 1 with
  | .returned v, .done =>
    decide (v = out.value ∧ z.state.pool.spent = out.state.ticks ∧
      z.order = List.replicate (answers out).length 1 ∧ z.bits = [])
  | _, _ => false

def check (bs : List UInt8) (depth : Nat) (c : Codes Raw.Full.Value)
    (req : HostBox.Request obs) : Option (Schema.Program × Result obs) := do
  let p ← Registry.check bs depth req.fid
  let .success out := HostReserve.enter p req | none
  let f ← p.fns[req.fid]?
  guard (fits p false 64 f.ret out.value)
  let xs := answers out
  let [z] ← Draws.tree Raw.machine p req.budget c xs.length (script xs)
    (initial Raw.machine p req.fid 0) | none
  guard (observed out z)
  return (p,out)

variable {bs : List UInt8} {depth : Nat} {p : Schema.Program} {req : HostBox.Request obs}
    {out : Result obs} {c : Codes Raw.Full.Value} {z : Draws.Leaf Raw.Window Raw.Full.Value}

theorem checked : check bs depth c req = some (p,out) ↔
    Registry.check bs depth req.fid = some p ∧ HostReserve.enter p req = .success out ∧
    ∃ f, p.fns[req.fid]? = some f ∧ fits p false 64 f.ret out.value = true ∧
      ∃ z, Draws.tree Raw.machine p req.budget c (answers out).length (script (answers out))
        (initial Raw.machine p req.fid 0) = some [z] ∧ observed out z = true := by
  constructor
  · intro ok
    simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨p,scan,ok⟩ := ok
    split at ok <;> try contradiction
    rename_i out run
    simp only [Option.bind_eq_some_iff,Calls.guarded] at ok
    obtain ⟨f,idx,_,typed,_,tree,ok⟩ := ok
    split at ok <;> try contradiction
    simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨_,good,rfl,rfl⟩ := ok
    exact ⟨scan,run,f,idx,typed,_,tree,good⟩
  · rintro ⟨scan,run,f,idx,typed,z,tree,good⟩
    simp only [check,scan,run,idx,tree,typed,good,guard,if_true,Option.bind_eq_bind,
      Option.bind_some,Option.pure_def]

theorem observedIff : observed out z = true ↔
    z.state.pool.stop = .returned out.value ∧ z.state.pool.spent = out.state.ticks ∧
    z.order = List.replicate (answers out).length 1 ∧ z.bits = [] ∧ z.rest 1 = .done := by
  constructor
  · unfold observed
    split <;> intro ok <;> try contradiction
    rename_i v returned done
    obtain ⟨rfl,time,order,bits⟩ := of_decide_eq_true ok
    exact ⟨returned,time,order,bits,done⟩
  rintro ⟨returned,time,order,bits,done⟩
  simp [observed,returned,done,time,order,bits]

open HostLive.StaticFlow.ReturnSlots

theorem returnedFits (run : HostReserve.enter p req = .success out) :
    ∃ f, p.fns[req.fid]? = some f ∧ fits p false 64 f.ret out.value = true := by
  obtain ⟨f,_,_,idx,_,_,drive⟩ := reserveOpened run
  obtain ⟨same,finish⟩ := Reserved.preserved drive
  change slots out.memory.host.calls = some (req.fid,Calls.viewsOf f,Calls.loansOf f) at same
  have alone : out.memory.host.calls.saved = [] :=
    List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp finish).1).1).1
  simp only [slots,Calls.State.bottom,Calls.State.tags,Calls.State.acts,alone,
    List.map_cons,List.map_nil,List.getLast?_singleton,Option.map_some,Calls.tag,
    Option.some.injEq,Prod.mk.injEq] at same
  have fn : p.fns[out.memory.host.calls.live.fid]? = some f := by rw [same.1,idx]
  simp only [Calls.finish,fn,Bool.and_eq_true] at finish
  exact ⟨f,idx,finish.2.1⟩

theorem fromLeaf (scan : Registry.check bs depth req.fid = some p)
    (run : HostReserve.enter p req = .success out)
    (tree : Draws.tree Raw.machine p req.budget c (answers out).length (script (answers out))
      (initial Raw.machine p req.fid 0) =
        some [leaf 0 out.value out.state.ticks (answers out).length]) :
    check bs depth c req = some (p,out) := by
  obtain ⟨f,idx,typed⟩ := returnedFits run
  exact checked.mpr ⟨scan,run,f,idx,typed,_,tree,
    observedIff.mpr ⟨rfl,rfl,rfl,rfl,rfl⟩⟩

#print axioms returnedFits
#print axioms fromLeaf
#print axioms checked
#print axioms observedIff
end Makoto.S1.Cooperative.Network.Typed.LaunchTape
