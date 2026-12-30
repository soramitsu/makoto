import DataStreamEntry

/-! Both real byte drivers read the same program. The console cursor
    advances in the call memory while the world, host tape, stock and
    allocation cursor are unchanged in every history frame. -/
namespace Makoto.S1.Raw.Full.Calls.Series
open Schema HostLive
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3900000

open HostReserve.Bridge.Stream (memory)

variable {p : Schema.Program} {bytes : List UInt8} {q : Plan}
  {obs : HostBox.Obs} {a : HostBox.Request obs}

def image (p : Schema.Program) (a : HostBox.Request obs) (out : Good) : HostBox.Result obs :=
  .success ⟨out.state,memory p a out.memory,out.value,out.choices,out.history.map (memory p a)⟩

theorem both (ok : verify bytes = some (p,q)) (a : HostBox.Request obs)
    (entry : a.fid = q.fid) (args : a.args = []) :
    (q.paid a.budget a.fuel ∧ ∃ out,
      streamedEntry bytes q.fid [] a.budget a.fuel a.input = .success out ∧
      Answered p q a.budget a.fuel a.input out ∧ HostReserve.entry bytes a = image p a out) ∨
    (¬ q.paid a.budget a.fuel ∧ ∃ site ticks,
      streamedEntry bytes q.fid [] a.budget a.fuel a.input = .rejected .limit site ticks ∧
      HostReserve.entry bytes a = .rejected .limit site ticks) := by
  have h := checked ok
  have eq : HostReserve.Bridge.Stream.run bytes a =
      streamedEntry bytes q.fid [] a.budget a.fuel a.input := by
    rw [HostReserve.Bridge.Stream.run,entry,args]
  rcases execution h a.budget a.fuel a.input with
    ⟨paid,out,hit,ans⟩|⟨short,site,ticks,cut⟩
  · exact .inl ⟨paid,out,hit,ans,
      HostReserve.Bridge.Stream.success h.read h.host h.alloc (eq.trans hit)⟩
  · exact .inr ⟨short,site,ticks,cut,
      HostReserve.Bridge.Stream.cut h.read h.host h.alloc (eq.trans cut)⟩

theorem successIff (ok : verify bytes = some (p,q)) (a : HostBox.Request obs)
    (entry : a.fid = q.fid) (args : a.args = []) :
    (∃ out, HostReserve.entry bytes a = .success out) ↔
      0 < a.budget.depth ∧ q.slots.length+1 ≤ a.budget.steps ∧ q.slots.length+1 ≤ a.fuel := by
  rcases both ok a entry args with ⟨paid,out,_,_,done⟩|⟨short,_,_,_,cut⟩
  · exact ⟨fun _ => paid,fun _ => ⟨_,done⟩⟩
  · constructor
    · rintro ⟨out,ran⟩
      rw [ran] at cut
      contradiction
    · exact fun paid => (short paid).elim

theorem exactResult (ok : verify bytes = some (p,q)) (a : HostBox.Request obs)
    (entry : a.fid = q.fid) (args : a.args = []) (paid : q.paid a.budget a.fuel) :
    ∃ out, HostReserve.entry bytes a = .success out ∧
      out.value = byteValue (a.input (q.slots.idxOf q.result)) ∧
      out.state.ticks = q.slots.length+1 ∧
      (∀ i, out.memory.host.calls.input i = a.input (i+q.slots.length)) ∧
      (∀ k ∈ q.slots, out.memory.host.calls.live.store.locals[k]? =
        some (byteValue (a.input (q.slots.idxOf k)))) ∧
      (∀ m ∈ out.memory :: out.history, m.next = a.next ∧
        m.stock = HostReserve.Bridge.Stream.stock p a ∧
        m.host.world = a.world ∧ m.host.tape = a.tape) := by
  obtain ⟨_,out,_,ans,done⟩ := (both ok a entry args).resolve_right fun h => h.1 paid
  refine ⟨_,done,ans.value,ans.ticks,?_,ans.slots,?_⟩
  · intro i
    exact congrFun ans.suffix i
  · intro m pos
    rcases List.mem_cons.mp pos with rfl|rest
    · exact ⟨rfl,rfl,rfl,rfl⟩
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp rest
      exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms both
#print axioms successIff
#print axioms exactResult
end Makoto.S1.Raw.Full.Calls.Series
