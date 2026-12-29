import EchoStartRun

/-! Read the two scalar inputs and the external handle pair from the
    actual closure argument frame. No conversion of shared values into
    ordinary Full.Value is needed. -/

namespace Makoto.S1.Raw.Full.Goal.EchoStart
open Schema HostLive HostBuffers EchoReceive
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def RepresentsInput (source : EchoShared.LocalFrame)
    (table : FixedSlots.Table SharedCells.Handle) (s : Store) : Prop :=
  (∃ fd task : Int, source 0 = some (S1.Value.num .i64 fd) ∧
    source 3 = some (S1.Value.num .u64 task) ∧
    s.locals[0]? = some (number fd .I64) ∧ s.locals[3]? = some (number task .U64)) ∧
  (∀ i, i = 1 ∨ i = 2 → ∃ h, table i = some h ∧
    source i = some (SharedCells.wrapped h) ∧ s.locals[i]? = some empty)

theorem represented (mu at' : SharedCells.Handle) (fd task : Int) :
    RepresentsInput (EchoShared.child mu at' fd task) (EchoClosure.handles mu at') (entry fd task) := by
  refine ⟨⟨fd,task,rfl,rfl,rfl,rfl⟩,?_⟩
  rintro i (rfl|rfl)
  · exact ⟨mu,rfl,rfl,rfl⟩
  · exact ⟨at',rfl,rfl,rfl⟩

variable {p : Schema.Program} {f : Func} {m : Calls.State} {fd task : Int}
    {b : Body} {next : Span} {obs : Machine.Obs} {fuel : Budget}
    {mu at' : SharedCells.Handle}

theorem Worker.handoff (point : Worker p f b next) (mutex : mu.kind = .mutex)
    (atomic : at'.kind = .atomic) (signed : Data.inRange .I64 fd = true)
    (valid : Data.inRange .U64 task = true) (active : m.live.fid = 7) (views : m.live.views = [])
    (w : Effects.World) (rs : Machine.Tape obs)
    (room : 11 ≤ fuel.steps) (depth : 1 < fuel.depth) :
    ∃ closure args x y,
      p.fns[14]? = some closure ∧ closure.body = some (EchoClosure.callBody args x y) ∧
      Closure.relay (EchoShared.child mu at' fd task) args =
        some (EchoShared.child mu at' fd task,EchoClosure.residue fd task) ∧
      Raw.beginAt machine p 14 = some ⟨EchoClosure.caller args x y 0,[],0⟩ ∧
      Raw.step machine p fuel {} ⟨EchoClosure.caller args x y 0,[],0⟩ =
        ⟨.call,.running,⟨Raw.start machine 7 b.code,[EchoClosure.caller args x y 1],1⟩⟩ ∧
      FixedSlots.Active p f (EchoClosure.handles mu at') (Raw.start machine 7 b.code).stack ∧
      RepresentsInput (EchoShared.child mu at' fd task) (EchoClosure.handles mu at') (entry fd task) ∧
      typed p f (entry fd task) = true ∧
      Trace p (initOps b.loop) ⟨Machine.put m (entry fd task),w,rs⟩
        ⟨Machine.put m (initialized fd task),w,rs⟩ ∧
      run p fuel [{},{},{},{}] ⟨Raw.start machine 7 b.code,[EchoClosure.caller args x y 1],1⟩ =
        some (cursor [EchoClosure.caller args x y 1] 5 (b.top true)) ∧
      Visit p f b next m w rs (initialized fd task) fd (bytes 4096) 0 0 fuel
        [EchoClosure.caller args x y 1] true 5 ∧
      InputsOK (tested (initialized fd task) 0 0) fd (bytes 4096) 0 ∧
      prepare p f (space (tested (initialized fd task) 0 0) 0) EchoReceive.kind =
        some (EchoReceive.site fd (bytes 4096) 0) := by
  obtain ⟨closure,g,args,x,y,code,idx,worker,body,codeEq,pass,initial,step,ext,_⟩ :=
    EchoClosure.start point.closure mutex atomic fd task fuel (by omega) depth
  rw [point.receive.worker] at worker
  cases worker
  rw [point.body] at codeEq
  cases codeEq
  obtain ⟨fit,init,control,visit⟩ := point.begin signed valid active views w rs
    [EchoClosure.caller args x y 1] (ticks := 1) (fuel := fuel) room
  have good := (visit.body (by decide)).2.1.toInputsOK
  exact ⟨closure,args,x,y,idx,body,pass,initial,step,ext,represented ..,fit,init,control,visit,
    good,EchoReceive.checked point.receive.types good⟩

#print axioms Worker.handoff
end Makoto.S1.Raw.Full.Goal.EchoStart
