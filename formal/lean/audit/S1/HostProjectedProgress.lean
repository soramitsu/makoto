import HostProjectedEngine

/-! Concrete progress and postconditions for a direct projection.
    Both refusal and success are ordinary steps. A positive granted
    amount supplies the next push's actual capacity precondition. -/
namespace Makoto.S1.HostReserve.Projected
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st mid u : Static.St} {s h t : Store}
    {k : StmtKind} {dst i fresh : Nat} {q : Schema.Place} {o : Schema.Operand}

variable {obs : Machine.Obs} {m : HostBox.Memory obs}
    {r : Plan} {x : Input} {d : Decision} {ids : List Nat}

theorem Ready.push (ready : Ready p s r x)
    (post : Heap.Post (x.site r).request (HostReserve.reply (x.site r) d))
    (granted : d.ok = true) (positive : 0 < x.n) (id : Nat) (v : Full.Value) :
    Heap.Pre (.vecPush ⟨x.vector.elems,d.cap⟩ v) ∧
      load s r.target = some x.before ∧
      Calls.operate .VecPush [x.after r d id,v] =
        some ([.node (.vec (name (x.site r) d id) d.cap) (x.vector.elems ++ [v]),empty],[],unit) := by
  obtain ⟨ok,w,eq,_,size,_⟩ := post.2
  cases eq
  have big : x.vector.elems.length + x.n ≤ d.cap := size granted
  have enough : x.vector.elems.length < d.cap := by omega
  exact ⟨⟨post.1,enough⟩,Static.loaded ready.found (Static.hasLive ready.fits),if_pos enough⟩

structure Outcome (p : Schema.Program) (f : Func) (u : Static.St)
    (m : HostBox.Memory obs) (r : Plan) (x : Input) (d : Decision)
    (oracle : Heap.Oracle) (fresh : Nat) (z : HostBox.Memory obs) : Prop where
  frame : StaticSite.Frame p f (Calls.viewsOf f) u z.host.calls
  written : Wrote m.host.calls.live.store z.host.calls.live.store r x d fresh
  fixed : Calls.Fixed p f m.host.calls.live.store z.host.calls.live.store
  named : z.host.calls.live.store.every StaticVec.label = true
  answer : Heap.run oracle m.next (x.site r).request = some (HostReserve.reply (x.site r) d,z.next)
  post : Heap.Post (x.site r).request (HostReserve.reply (x.site r) d)
  cursor : z.next = m.next + Heap.draws (x.site r).request
  flow : BoxOracle.Flow oracle (HostBox.box m) (HostBox.box z)
  flag : z.host.calls.live.store.locals[r.dst]? = some (bit d.ok)
  vector : load z.host.calls.live.store r.target = some (x.after r d fresh)
  prePush : d.ok = true → 0 < x.n → ∀ v,
    Heap.Pre (.vecPush ⟨x.vector.elems,d.cap⟩ v)
  shared : ∀ j ∈ m.host.calls.live.views,
    z.host.calls.live.store.locals[j]? = m.host.calls.live.store.locals[j]?

theorem progress (ok : compile p f st k = some (r,u)) (projected : extra k = true)
    (closed : Static.Closed p f) (live : StaticSite.Frame p f (Calls.viewsOf f) st m.host.calls)
    (names : m.host.calls.live.store.every StaticVec.label = true)
    (stock : m.stock = fresh::ids) (oracle : Heap.Oracle) :
    ∃ x, prepare p m.host.calls k = some (r,x) ∧ Ready p m.host.calls.live.store r x ∧
      ∃ z, perform oracle p m k = .ok {data := z} ∧
        Outcome p f u m r x (choose (x.site r) (oracle m.next)) oracle fresh z := by
  have rule := checked ok
  obtain ⟨x,prep,ready⟩ := rule.prepare live names
  let d := choose (x.site r) (oracle m.next)
  obtain ⟨t,write,model,valid⟩ := rule.model live.model ready names (oracle m.next) fresh
  have stored := installed.mp write
  obtain ⟨_,found,_⟩ := rule.vector ready stored
  obtain ⟨ans,post,draws⟩ := ready.reply oracle m.next
  have clear := (prepared prep).2.1
  refine ⟨x,prep,ready,deliver m t d ids,?_,stored.frame closed live model ids,stored,
    rule.fixed live.model ready stored,valid,ans,post,congrArg (m.next + ·) draws,
    (transfer (x.site r) oracle stock t).1,stored.slots.1,?_,
    fun yes pos v => (ready.push post yes pos fresh v).1,stored.stable clear⟩
  · simp [perform,rule.marked.1,projected,prep,stock,write,d]
  · exact Static.loaded found (Static.hasLive (ready.updated (oracle m.next) fresh).1)

theorem exhausted (ok : compile p f st k = some (r,u)) (projected : extra k = true)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m.host.calls)
    (names : m.host.calls.live.store.every StaticVec.label = true)
    (stock : m.stock = []) (oracle : Heap.Oracle) :
    perform oracle p m k = .error .limit := by
  have rule := checked ok
  obtain ⟨_,prep,_⟩ := rule.prepare live names
  simp [perform,rule.marked.1,projected,prep,stock]

#print axioms Ready.push
#print axioms progress
#print axioms exhausted
end Makoto.S1.HostReserve.Projected
