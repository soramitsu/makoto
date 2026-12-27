import HostHeapCallControl
import HostHeapStaticVec

/-! Resume the caller's continuation after a checked vector reservation,
    retaining the synchronization of both stacks through the step. -/
namespace Makoto.S1.HostReserve.StaticVec
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {obs : Obs} {p : Schema.Program} {f : Func} {s : Memory obs}
  {b : Raw.Budget} {c : Config Window} {x next : Window} {k : Spine Window}
  {l i j site : Nat} {o : Schema.Operand} {loc : Span} {st z : Static.St}

theorem nextOp (ok : check p f st l i j o = some z) (site : Nat) (loc : Span) :
    Raw.plan p {} ⟨kind l i j o,site,loc⟩ = .next := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨g,found,_,_,_,_,_,⟨sig,_⟩,_⟩ := ok
  simp [kind,Raw.plan,Raw.invoke,found,(bodyless sig).2.1]

/-- The reservation uses one instruction, regardless of the oracle decision.
    Neither the control stack nor the data stack acquires another caller. -/
theorem driveReserve
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (closed : Static.Closed p f) (synced : Calls.Synced b c s.host.calls)
    (stock : 0 < s.stock.length)
    (top : c.live.stack = .block x :: k)
    (found : machine.fetch x = some (⟨kind l i j o,site,loc⟩,next))
    (ok : check p f st l i j o = some z)
    (quiet : Calls.gentle f (kind l i j o) = true)
    (named : storage s.host.calls.live.store j = true)
    (time : c.ticks < b.steps) (oracle : Oracle) (root : Func) (n : Nat) :
    ∃ a id ids, s.stock = id::ids ∧ HostReserve.prepare p s.host.calls (kind l i j o) = some a ∧
      let d := choose a (oracle s.next)
      let t := HostReserve.apply oracle s a id ids
      drive machine (HostReserve.engine obs oracle) p root b (n+1) c s =
        (drive machine (HostReserve.engine obs oracle) p root b n
          (Stack.resume c next k 1) t).before {data := t} ∧
      Calls.Synced b (Stack.resume c next k 1) t.host.calls ∧
      t.host.calls.saved = s.host.calls.saved ∧
      StaticSite.Frame p f (Calls.viewsOf f) z t.host.calls ∧
      Calls.Fixed p f s.host.calls.live.store t.host.calls.live.store ∧
      storage t.host.calls.live.store j = true ∧
      (∀ q, storage s.host.calls.live.store q = true → storage t.host.calls.live.store q = true) ∧
      BoxOracle.Flow oracle (box s) (box t) ∧ s.stock.length ≤ t.stock.length+1 ∧
      Heap.run oracle s.next a.request = some (reply a d,t.next) ∧
      Heap.Post a.request (reply a d) ∧ t.next = s.next + Heap.draws a.request ∧
      t.host.calls.live.store.locals[l]? = some (bit d.ok) ∧
      t.host.calls.live.store.locals[j]? = some (a.value (name a d id) d.cap) := by
  obtain ⟨id,ids,names⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos stock)
  obtain ⟨a,prep,ran,frame,fixed,storage,run,post,draws,flag,vec⟩ :=
    progress closed live names ok quiet named oracle
  have event : Raw.step machine p b {} c = ⟨.next,.running,Stack.resume c next k 1⟩ := by
    rw [Static.fetched' top found time rfl,nextOp ok]
    rfl
  obtain ⟨supply,cost⟩ := HostReserve.flow a oracle names
  have sync : Calls.Synced b (Stack.resume c next k 1)
      (HostReserve.apply oracle s a id ids).host.calls :=
    ⟨synced.1,synced.2.1,synced.2.2.1,synced.2.2.2⟩
  exact ⟨a,id,ids,names,prep,Stack.proceed top found time ran frame.shape event root n,
    sync,rfl,frame,fixed,storage,fun _ => storageKept (HostReserve.prepared prep) _ _,
    supply,cost,run,post,draws,flag,vec⟩

#print axioms driveReserve
end Makoto.S1.HostReserve.StaticVec
