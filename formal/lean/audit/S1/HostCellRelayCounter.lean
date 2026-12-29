import HostCellRelaySearch

/-! Fix the caller depth, tape and data. If an atomic service
    completed at a clock reading covered by another allowance,
    its locator, checked trace and actual scheduler update replay. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Budget
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b d : Raw.Budget} {n : Nat}
    {w : Start} {a u : Table} {x : Continuous.Counter}

theorem counter (found : Continuous.locate p d w = some (.add n))
    (ok : Continuous.counter p d n w = some x)
    (depth : b.depth = d.depth) (paid : x.after.ticks ≤ b.steps) :
    Continuous.locate p b w = some (.add n) ∧ Continuous.counter p b n w = some x := by
  simp only [Continuous.counter,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true] at ok
  obtain ⟨f,slot,_,⟨fid,code⟩,go⟩ := ok
  split at go <;> try contradiction
  rename_i aux
  simp only [Option.bind_eq_some_iff,Prod.exists] at go
  obtain ⟨c,m,ran,done⟩ := go
  split at done <;> try contradiction
  rename_i cur tail top
  simp only [Option.bind_eq_some_iff,Prod.exists,Calls.guarded,
    Option.isNone_iff_eq_none] at done
  obtain ⟨stmt,next,fetch,_,⟨⟨⟨worker,_⟩,blank⟩,empty⟩,done⟩ := done
  split at done <;> try contradiction
  rename_i hit
  split at done <;> try contradiction
  rename_i status
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
    beq_iff_eq] at done
  obtain ⟨_,tick,rfl⟩ := done
  change (Raw.step Raw.machine p d {} c).state.ticks ≤ b.steps at paid
  have under : c.ticks < b.steps := by omega
  have atWorker := beq_iff_eq.mp worker
  have site : Raw.Full.place Raw.machine c.live.stack = 52 := by
    simp only [Raw.Full.place,top,fetch,Option.map_some,Option.getD_some]
    unfold EchoCounter.recognize at hit
    split at hit <;> first | rfl | contradiction
  have trace := continuous depth (Nat.le_of_lt under) ran
  obtain ⟨room,same⟩ := sameStep depth (.inl status) paid
  constructor
  · simp only [Continuous.locate,slot,Option.bind_eq_bind,Option.bind_some] at found ⊢
    have search : Continuous.find p f d (Raw.rank d w.ctrl+1) 0 w.ctrl w.data.host =
        some (.add (0+n)) := by rw [Nat.zero_add]; exact found
    have rescanned := rescan ran depth under atWorker site search (Nat.lt_succ_self _)
    rw [Nat.zero_add] at rescanned
    exact rescanned
  · simp only [Continuous.counter,slot,Option.bind_eq_bind,Option.bind_some,guard,fid,code,
      Bool.and_self,if_true,Option.pure_def,aux,trace,top,fetch,worker,room,Bool.not_false,
      blank,empty,hit,same,status,tick,beq_self_eq_true,Option.isNone_none]

theorem sameCounter {q : Start} (live : a.tasks.read 2 = some (.live 14 w))
    (found : Continuous.locate p d w = some (.add n))
    (ok : Continuous.Rounds.next p d a = some u) (after : u.tasks.read 2 = some (.live 14 q))
    (depth : b.depth = d.depth) (paid : q.ctrl.ticks ≤ b.steps) :
    Continuous.Rounds.next p b a = some u := by
  have go := ok
  simp only [Continuous.Rounds.next,live,found,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at go
  obtain ⟨x,checked,_,_,go⟩ := go
  split at go <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at go
  obtain ⟨_,_,rfl⟩ := go
  change some (Tasks.Thread.live 14 (x.k 35 _) : Tasks.Thread Start Raw.Full.Value) = _ at after
  cases Option.some.inj after
  obtain ⟨scan,run⟩ := counter found checked depth paid
  simp only [Continuous.Rounds.next,live,scan,found,Option.bind_eq_bind,Option.bind_some,
    run,checked] at ok ⊢
  exact ok

#print axioms counter
#print axioms sameCounter
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Budget
