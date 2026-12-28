import HostReserveStep

/-! Add reservation to HostBox. The active call state, shared views,
    saved callers, host tape and allocation stream retain their existing
    meanings. Every other operation runs in the unchanged mixed engine. -/
namespace Makoto.S1.HostReserve
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {obs : Obs} {o : Oracle} {p : Schema.Program} {f : Func}
  {s : HostBox.Memory obs} {a : Site} {k : StmtKind} {id : Nat} {ids : List Nat}

def apply (o : Oracle) (s : HostBox.Memory obs) (a : Site) (id : Nat) (ids : List Nat) : HostBox.Memory obs :=
  let d := choose a (o s.next)
  commit s ⟨write s.host.calls.live.store a d id,s.next + d.asked.toNat,
    if d.grew then ids else s.stock⟩

def perform (o : Oracle) (p : Schema.Program) (s : HostBox.Memory obs) (k : StmtKind) : X (HostBox.Change obs) :=
  if marked p k then
    match prepare p s.host.calls k,s.stock with
    | some a,id::ids => .ok {data := apply o s a id ids}
    | some _,[] => .error .limit
    | none,_ => .error .invalid
  else HostBox.perform o p s k

def engine (obs : Obs) (o : Oracle) : Engine (HostBox.Memory obs) Raw.Full.Value Raw.Full.Fault :=
  {HostBox.engine obs o with perform := fun p _ => perform o p}

theorem checked (ok : prepare p s.host.calls k = some a) (stock : s.stock = id::ids)
    (shape : Calls.shape p s.host.calls = true) (o : Oracle) :
    let d := choose a (o s.next)
    let t := apply o s a id ids
    perform o p s k = .ok {data := t} ∧
    Calls.shape p t.host.calls = true ∧
    Heap.run o s.next a.request = some (reply a d,t.next) ∧ Heap.Post a.request (reply a d) ∧
    t.next = s.next + Heap.draws a.request ∧
    t.host.calls.live.store.locals[a.dst]? = some (bit d.ok) ∧
    t.host.calls.live.store.locals[a.root]? = some (a.value (name a d id) d.cap) := by
  have ready := prepared ok
  obtain ⟨f,_,_,_,_,active,_⟩ := ready.caller
  have result := contract ready o s.next
  have side := slots ready (choose a (o s.next)) id
  refine ⟨?_,?_,agrees a o s.next,result.1,result.2,side.1,side.2.1⟩
  · simp only [perform,ready.tag,ite_true,ok,stock]
  · simp only [Calls.shape,Calls.State.acts,apply,HostBox.commit,Machine.put,
      List.all_cons,active,Bool.and_eq_true] at shape ⊢
    exact ⟨typed ready active shape.1 result.1 id,shape.2⟩

theorem flow (a : Site) (o : Oracle) (stock : s.stock = id::ids) :
    let t := apply o s a id ids
    BoxOracle.Flow o (box s) (box t) ∧ s.stock.length ≤ t.stock.length+1 := by
  let d := choose a (o s.next)
  have answer : d.asked = true → d.ok = o s.next := (policy a (o s.next)).2.1
  change (s.next ≤ s.next + d.asked.toNat ∧
    ∃ issued, s.stock = issued ++ (if d.grew then ids else s.stock) ∧
      BoxOracle.grants o (s.next + d.asked.toNat) = BoxOracle.grants o s.next + issued.length) ∧
    s.stock.length ≤ (if d.grew then ids else s.stock).length + 1
  cases ask : d.asked
  · exact ⟨⟨Nat.le_refl _,[],by simp [Decision.grew,ask],rfl⟩,by simp [Decision.grew,ask]⟩
  · cases val : o s.next
    · exact ⟨⟨Nat.le_succ _,[],by simp [Decision.grew,ask,answer ask,val],by
        change BoxOracle.grants o (s.next+1) = _
        simp [BoxOracle.grants,val]⟩,by simp [Decision.grew,ask,answer ask,val]⟩
    · exact ⟨⟨Nat.le_succ _,[id],by simp [Decision.grew,ask,answer ask,val,stock],by
        change BoxOracle.grants o (s.next+1) = _
        simp [BoxOracle.grants,val]⟩,by simp [Decision.grew,ask,answer ask,val,stock]⟩

theorem kept (ready : Ready p s.host.calls k a) (stock : s.stock = id::ids) (o : Oracle) :
    Kept (HostBox.engine obs o) s {data := apply o s a id ids} := by
  let d := choose a (o s.next)
  let t := write s.host.calls.live.store a d id
  obtain ⟨_,_,frame,len,_,retired⟩ := slots ready d id
  have stable : ∀ i ∈ s.host.calls.live.views, t.locals[i]? = s.host.calls.live.store.locals[i]? :=
    fun i view => frame i (ready.views i view).1 (ready.views i view).2
  constructor
  · intro i
    have counts : t.inventory.count i + (if d.grew then ids else s.stock).count i =
        s.host.calls.live.store.inventory.count i + s.stock.count i := by
      rw [show t = _ from rfl,inventory ready d id i]
      cases d.grew <;> simp [stock,List.count_cons] <;> omega
    have active := Calls.kept (a := i) (x := s.host.calls.live) len stable counts
    simp only [books,apply,commit,Machine.put,List.count_append,Calls.booksCount,
      Calls.State.acts,Calls.totalCons,emitted,List.count_nil,Nat.add_zero]
    dsimp only [t,d] at active
    omega
  · refine ⟨dead a d,?_⟩
    simp only [HostBox.engine,Machine.engine,Calls.engine,apply,commit,Machine.put,
      Calls.State.acts,List.flatMap_cons,write,d,List.append_assoc]

variable {e : HostBox.Change obs}

private theorem keepsOld (h : Kept (HostBox.engine obs o) s e) : Kept (engine obs o) s e := by
  refine ⟨fun i => ?_,h.2⟩
  have eq : emitted (engine obs o) e.result = emitted (HostBox.engine obs o) e.result := by
    cases e.result <;> rfl
  rw [eq]
  exact h.1 i

theorem casesOf (ok : perform o p s k = .ok e) :
    HostBox.perform o p s k = .ok e ∨
    ∃ a id ids, Ready p s.host.calls k a ∧ s.stock = id::ids ∧ e = {data := apply o s a id ids} := by
  unfold perform at ok
  split at ok
  · split at ok <;> try contradiction
    rename_i a id ids prep stock
    cases ok
    exact .inr ⟨a,id,ids,prepared prep,stock,rfl⟩
  · exact .inl ok

theorem lawful (obs : Obs) (o : Oracle) : Lawful (engine obs o) where
  keeps p f s k e ok := by
    apply keepsOld
    rcases casesOf ok with plain | ⟨a,id,ids,ready,stock,rfl⟩
    · exact (HostBox.lawful obs o).keeps p f s k e plain
    · exact kept ready stock o
  lists p f s k e ok := by
    rcases casesOf ok with plain | ⟨a,id,ids,ready,stock,rfl⟩
    · exact (HostBox.lawful obs o).lists p f s k e plain
    · obtain ⟨_,_,_,_,rfl,_⟩ := ready.caller
      exact ⟨false,rfl⟩
  tests s c e ok := by
    obtain ⟨balance,advice⟩ := (HostBox.lawful obs o).tests s c e ok
    exact ⟨keepsOld balance,advice⟩

#print axioms checked
#print axioms flow
#print axioms lawful
end Makoto.S1.HostReserve
