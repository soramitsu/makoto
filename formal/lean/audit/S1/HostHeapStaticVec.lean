import HostReserveEngine
import HostStackReturn
import HostRandomReady

/-! A static transfer for vec_try_reserve in the mixed heap engine. Model
    typing bounds the vector extent but does not relate capacity to the
    optional backing allocation. Track that one property separately. -/

namespace Makoto.S1.HostReserve.StaticVec
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {obs : Obs} {p : Schema.Program} {f : Func} {s : Memory obs}
    {m : Calls.State} {l i j : Nat} {o : Schema.Operand} {st z : Static.St}
    {id : Nat} {ids : List Nat} {t : Store} {ty : Schema.Ty}

/-- Storage names are present exactly for nonzero capacities. -/
def storage (t : Store) (j : Nat) : Bool :=
  match t.locals[j]? with
  | some (.node (.vec old cap) _) => old.isSome == decide (0 < cap)
  | _ => true

def check (p : Schema.Program) (f : Func) (st : Static.St) (l i j : Nat)
    (o : Schema.Operand) : Option Static.St := do
  let g ← p.fns[i]?
  let ty ← getType f j
  let _ ← stride ty
  guard (signature p f g ty ∧ mutableRoot f j ∧ destination f l ∧
    st.ready ⟨j,[]⟩ ∧ RandomReady.count f st o)
  let u ← st.set j true true
  u.set l true false

private theorem rootType (ok : getType f j = some ty) :
    ∃ d, f.locals[j]? = some d ∧ d.ty = .Vec ty := by
  simp only [getType,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨d,found,eq⟩ := ok
  split at eq <;> try contradiction
  cases eq
  exact ⟨_,found,by assumption⟩

private theorem slotType (ok : destination f l = true) :
    ∃ d, f.locals[l]? = some d ∧ d.ty = .Bool := by
  unfold destination at ok
  split at ok <;> try contradiction
  exact ⟨_,by assumption,rfl⟩

private theorem unblocked (types : TicketTypes f t) (root : getType f j = some ty)
    (dst : destination f l = true) : j ≠ l ∧ HostLive.clear t l (some j) = true := by
  obtain ⟨d,found,vec⟩ := rootType root
  obtain ⟨e,slot,bit⟩ := slotType dst
  refine ⟨?_,List.all_eq_true.mpr ?_⟩
  · rintro rfl
    rw [found] at slot
    cases slot
    rw [vec] at bit
    contradiction
  · intro x mem
    obtain ⟨a,idx,eq⟩ := types x mem
    simp only [Bool.and_eq_true,bne_iff_ne,ne_eq,Option.some.injEq]
    constructor
    · intro clash
      rw [clash,slot] at idx
      cases idx
      rw [bit] at eq
      contradiction
    · intro clash
      rw [clash,found] at idx
      cases idx
      rw [vec] at eq
      contradiction

private theorem vacancy (model : Static.Models p f st t) (ok : destination f l = true) :
    vacant t l = true := by
  obtain ⟨d,slot,eq⟩ := slotType ok
  have lt : l < t.locals.length := by
    rw [model.size]
    exact (List.getElem?_eq_some_iff.mp slot).choose
  obtain ⟨v,hit⟩ := (show ∃ v, t.locals[l]? = some v from ⟨_,List.getElem?_eq_getElem lt⟩)
  have typed := model.typed _ _ _ hit slot
  rw [eq] at typed
  unfold vacant
  rw [hit]
  cases typed <;> rfl

theorem prepareCall (closed : Static.Closed p f) (live : StaticSite.Frame p f (Calls.viewsOf f) st m)
    (named : storage m.live.store j = true) (ok : check p f st l i j o = some z)
    (quiet : Calls.gentle f (kind l i j o) = true) :
    ∃ a, HostReserve.prepare p m (kind l i j o) = some a := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨g,fn,ty,root,width,step,_,⟨sig,mutable,dst,ready,count⟩,_⟩ := ok
  obtain ⟨d,found,vec⟩ := rootType root
  obtain ⟨v,slot,_,good⟩ := Static.fromRoot live.model found ready
  have fit := Static.slotFits (closed.locals _ _ found) good
  rw [vec] at good fit
  obtain ⟨sep,tickets⟩ := unblocked live.tickets root dst
  obtain ⟨amount,read⟩ := RandomReady.extent live.model count
  have free : HostBox.clear m (kind l i j o) = true := by
    unfold HostBox.clear
    rw [live.shared]
    exact (Bool.and_eq_true_iff.mp quiet).1
  cases good with
  | gap => contradiction
  | @vec _ old cap xs len all =>
    have high : cap ≤ Heap.usizeMax := by unfold Heap.usizeMax; omega
    simp only [storage,slot,beq_iff_eq] at named
    refine ⟨⟨j,l,old,⟨xs,cap⟩,amount.toNat,width,ty⟩,?_⟩
    simp only [kind,HostReserve.prepare,live.active,fn,root,step,Option.bind_eq_bind,Option.bind_some]
    unfold kind at free
    simp [sig,mutable,dst,sep,vacancy live.model dst,tickets,free,slot,named,len.1,high,fit,read,guard]

variable {a : HostReserve.Site} {d : Decision} {k : StmtKind}

private theorem updated (ready : HostReserve.Ready p m k a)
    (post : Heap.Post a.request (reply a d)) (id : Nat) :
    Static.Has p false (.Vec a.element) (a.value (name a d id) d.cap) := by
  have typed := Static.fitsHas ready.complete
  have wf : a.vector.elems.length ≤ d.cap ∧ d.cap ≤ Heap.usizeMax := post.1
  have bound : d.cap < 2^64 := by unfold Heap.usizeMax at wf; omega
  cases typed with
  | vec _ all => exact .vec ⟨wf.1,bound⟩ all

private theorem locations {i' : Nat} {o' : Schema.Operand}
    (eq : kind l i j o = kind a.dst i' a.root o') : l = a.dst ∧ j = a.root := by
  simp only [kind,StmtKind.Call.injEq,Option.some.injEq,List.cons.injEq,Arg.Mut.injEq,
    Schema.Place.mk.injEq] at eq
  exact ⟨eq.1,eq.2.2.1.1.1⟩

private theorem models (live : StaticSite.Frame p f (Calls.viewsOf f) st m)
    (ready : HostReserve.Ready p m (kind l i j o) a)
    (ok : check p f st l i j o = some z)
    (post : Heap.Post a.request (reply a d)) (id : Nat) :
    Static.Models p f z (HostReserve.write m.live.store a d id) := by
  obtain ⟨g,_,_,_,call,active,_,_,_,root,dst,_⟩ := ready.caller
  rw [live.active] at active
  cases active
  obtain ⟨rfl,rfl⟩ := locations call
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,_,_,u,first,last⟩ := ok
  obtain ⟨v,decl,vec⟩ := rootType root
  obtain ⟨b,found,bool⟩ := slotType dst
  have replace := replaces ready d id
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at replace
  obtain ⟨r,wrote,t,flag,eq⟩ := replace
  have new := updated ready post id
  have mid := Static.setModels live.model first decl wrote
    (by rw [vec]; exact Static.widen new) (fun _ => Static.hasLive new) (by simp)
  have final := Static.setModels mid last found flag
    (by rw [bool]; exact .bit) (fun _ => Static.hasLive (p := p) (ty := .Bool) .bit)
    (by simp [bit,Full.Value.owners,Kind.owns])
  rw [← eq]
  exact Static.retire final

theorem fixed (active : p.fns[m.live.fid]? = some f)
    (ready : HostReserve.Ready p m k a) (d : Decision) (id : Nat) :
    Calls.Fixed p f m.live.store (HostReserve.write m.live.store a d id) := by
  obtain ⟨g,_,_,_,_,idx,_,_,_,root,dst,_⟩ := ready.caller
  rw [active] at idx
  cases idx
  obtain ⟨v,decl,vec⟩ := rootType root
  obtain ⟨b,found,bool⟩ := slotType dst
  intro j x slot sliced
  have ne : j ≠ a.root := by
    rintro rfl
    rw [slot] at decl
    cases decl
    rw [vec] at sliced
    contradiction
  have far : j ≠ a.dst := by
    rintro rfl
    rw [slot] at found
    cases found
    rw [bool] at sliced
    contradiction
  exact (show Calls.Same j _ _ from
    ⟨(slots ready d id).2.2.2.1,(slots ready d id).2.2.1 j ne far⟩).stays

theorem storageAfter (ready : HostReserve.Ready p m k a) (yes : Bool) (id : Nat) :
    storage (HostReserve.write m.live.store a (choose a yes) id) a.root = true := by
  let d := choose a yes
  obtain ⟨_,_,more,same⟩ := policy a yes
  unfold storage
  rw [(slots ready d id).2.1]
  change ((name a d id).isSome == decide (0 < d.cap)) = true
  cases grew : d.grew with
  | false =>
    have eq : d.cap = a.vector.cap := same grew
    simp [name,grew,eq,ready.old]
  | true =>
    have pos : 0 < d.cap := Nat.lt_of_le_of_lt (Nat.zero_le _) (more grew)
    simp [name,grew,pos]

theorem storageKept (ready : HostReserve.Ready p m k a) (yes : Bool) (id : Nat)
    (ok : storage m.live.store j = true) :
    storage (HostReserve.write m.live.store a (choose a yes) id) j = true := by
  by_cases root : j = a.root
  · subst j
    exact storageAfter ready yes id
  obtain ⟨set,_,other,_⟩ := slots ready (choose a yes) id
  by_cases dst : j = a.dst
  · subst j
    unfold storage
    rw [set]
    rfl
  unfold storage
  rw [other j root dst]
  exact ok

theorem progress (closed : Static.Closed p f)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (stock : s.stock = id::ids) (ok : check p f st l i j o = some z)
    (quiet : Calls.gentle f (kind l i j o) = true) (named : storage s.host.calls.live.store j = true)
    (oracle : Oracle) :
    ∃ a, HostReserve.prepare p s.host.calls (kind l i j o) = some a ∧
      let d := choose a (oracle s.next)
      let t := HostReserve.apply oracle s a id ids
      HostReserve.perform oracle p s (kind l i j o) = .ok {data := t} ∧
      StaticSite.Frame p f (Calls.viewsOf f) z t.host.calls ∧
      Calls.Fixed p f s.host.calls.live.store t.host.calls.live.store ∧
      storage t.host.calls.live.store j = true ∧
      Heap.run oracle s.next a.request = some (reply a d,t.next) ∧ Heap.Post a.request (reply a d) ∧
      t.next = s.next + Heap.draws a.request ∧
      t.host.calls.live.store.locals[l]? = some (bit d.ok) ∧
      t.host.calls.live.store.locals[j]? = some (a.value (name a d id) d.cap) := by
  obtain ⟨a,found⟩ := prepareCall closed live named ok quiet
  have ready := HostReserve.prepared found
  obtain ⟨_,_,_,_,call,_⟩ := ready.caller
  obtain ⟨rfl,rfl⟩ := locations call
  obtain ⟨ran,shape,run,post,draws,flag,vec⟩ := checked found stock live.shape oracle
  exact ⟨a,found,ran,⟨live.active,live.shared,shape,models live ready ok post id,live.tickets⟩,
    fixed live.active ready _ _,storageAfter ready _ _,run,post,draws,flag,vec⟩

#print axioms prepareCall
#print axioms storageKept
#print axioms progress
end Makoto.S1.HostReserve.StaticVec
