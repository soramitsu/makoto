import HostRangeReplay
import HostReadReady
import HostStaticWrite
import HostTicketClear
import HostEngine

/-! Check the host transition using only declarations, incoming static
    facts and the read-only views of the current frame. The destination
    ticket condition follows from the type of each recorded index. -/
namespace Makoto.S1.HostLive.StaticSite
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

def advance (p : Schema.Program) (f : Func) (views : List Nat) (st : Static.St) :
    StmtKind → Option Static.St
  | k@(.Call (some dst) (.Fn _) args []) => do
    let slot ← if RangeReady.check p f st k then some none
      else if ReadReady.check p f st k then some (ReadReady.slot args) else none
    guard (views.all fun i => i != dst && some i != slot)
    return StaticWrite.after st dst slot
  | _ => none

structure Frame (p : Schema.Program) (f : Func) (views : List Nat) (st : Static.St) (m : Calls.State) : Prop where
  active : p.fns[m.live.fid]? = some f
  shared : m.live.views = views
  shape : Calls.shape p m = true
  model : Static.Models p f st m.live.store
  tickets : TicketTypes f m.live.store

variable {p : Schema.Program} {f : Func} {st post : Static.St} {views : List Nat}
  {m : Calls.State} {k : StmtKind} {out : Store} {a : Site}
  {obs : Machine.Obs} {r : Host.Reply} {w u : Effects.World}

theorem Frame.typed (live : Frame p f views st m) : Full.typed p f m.live.store = true := by
  have shape := live.shape
  simp only [Calls.shape,Calls.State.acts,List.all_cons,live.active,Bool.and_eq_true] at shape
  exact shape.1

private theorem machine (live : Frame p f views st m)
    (prep : prepare p f m.live.store k = some a)
    (write : (views.all fun j => j != a.dst && some j != a.slot) = true) :
    Machine.check p m k = some (f,a) := by
  simp only [Machine.check,live.active,prep,Machine.writable,live.shared,write,guard,if_true,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def]

theorem site (checked : advance p f views st k = some post) (live : Frame p f views st m) :
    ∃ a, Machine.check p m k = some (f,a) ∧ post = StaticWrite.after st a.dst a.slot := by
  unfold advance at checked
  split at checked <;> try contradiction
  rename_i dst i args
  split at checked
  · rename_i pass
    have tickets := RangeReady.ticketSafeOfTypes pass live.tickets
    obtain ⟨op,xs,prep⟩ := RangeReady.prepareCall pass live.model live.typed tickets
    simp only [Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Calls.guarded,
      Option.pure_def,Option.some.injEq] at checked
    obtain ⟨_,viewsOk,rfl⟩ := checked
    exact ⟨_,machine live prep viewsOk,rfl⟩
  · split at checked <;> try contradiction
    rename_i pass
    obtain ⟨op,xs,j,bs,slot,prep⟩ := ReadReady.prepareCall pass live.model (readClear pass live.tickets)
    simp only [slot,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Calls.guarded,
      Option.pure_def,Option.some.injEq] at checked
    obtain ⟨_,viewsOk,rfl⟩ := checked
    exact ⟨_,machine live prep viewsOk,rfl⟩

theorem preserved (checked : advance p f views st k = some post) (live : Frame p f views st m)
    (ok : Machine.check p m k = some (f,a))
    (done : HostLive.step p f k obs m.live.store w r = some (out,u)) :
    Frame p f views post (Machine.put m out) ∧ out.tickets = m.live.store.tickets := by
  obtain ⟨site',other,eq⟩ := site checked live
  rw [ok,Option.some.injEq,Prod.mk.injEq] at other
  cases other.2
  subst post
  obtain ⟨next,same⟩ := StaticWrite.stepModels live.model (Machine.checked ok).2.1 done
  have tickets : TicketTypes f out := by
    unfold TicketTypes
    rw [same]
    exact live.tickets
  exact ⟨⟨live.active,live.shared,Machine.hostShape ok done live.shape,next,tickets⟩,same⟩

/-- Any legal choice of completed replies advances the actual engine
    and leaves a frame for the same subsequent static check. -/
theorem progress (checked : advance p f views st k = some post) (live : Frame p f views st m)
    (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ out u, Machine.perform p ⟨m,w,rs⟩ k =
      .ok {data := ⟨Machine.put m out,u,Machine.tail rs⟩} ∧
      Frame p f views post (Machine.put m out) ∧ out.tickets = m.live.store.tickets := by
  obtain ⟨_,ok,_⟩ := site checked live
  obtain ⟨_,_,done⟩ := Machine.admitted ok rs w
  exact ⟨_,_,Machine.host ok done,preserved checked live ok done⟩

#print axioms site
#print axioms preserved
#print axioms progress
end Makoto.S1.HostLive.StaticSite
