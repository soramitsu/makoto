import HostReserve

/-! The concrete policy agrees with Heap.run. Reserve never moves
    the elements out of the vector. A successful growth uses a fresh
    logical name and retires the previous storage, if present. -/
namespace Makoto.S1.HostReserve
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 3000000

structure Decision where
  ok : Bool
  cap : Nat
  asked : Bool

def Decision.grew (d : Decision) := d.asked && d.ok

def choose (a : Site) (yes : Bool) : Decision :=
  let want := a.vector.elems.length + a.n
  let bound := Heap.limit a.width
  let cap := a.vector.cap
  if want ≤ cap then ⟨true,cap,false⟩
  else if want ≤ bound then
    if yes then
      ⟨true,if cap ≤ bound / 2 ∧ cap * 2 > want then cap * 2 else want,true⟩
    else ⟨false,cap,true⟩
  else ⟨false,cap,false⟩

def reply (a : Site) (d : Decision) : Heap.Reply Raw.Full.Value :=
  .reserved d.ok {a.vector with cap := d.cap}

def name (a : Site) (d : Decision) (fresh : Nat) : Option Nat :=
  if d.grew then some fresh else a.old

def dead (a : Site) (d : Decision) : List Nat :=
  if d.grew then a.old.toList else []

def write (s : Store) (a : Site) (d : Decision) (fresh : Nat) : Store :=
  let xs := s.locals.set a.root (a.value (name a d fresh) d.cap)
  {s with locals := xs.set a.dst (bit d.ok),retired := dead a d ++ s.retired}

variable {p : Schema.Program} {m : Calls.State} {a : Site} {k : StmtKind}
  {f : Func} {d : Decision}

theorem agrees (a : Site) (o : Oracle) (n : Nat) :
    let d := choose a (o n)
    Heap.run o n a.request = some (reply a d,n + d.asked.toNat) := by
  let want := a.vector.elems.length + a.n
  let bound := Heap.limit a.width
  let cap := a.vector.cap
  change some (if want ≤ cap then (Heap.Reply.reserved true a.vector,n)
    else if want ≤ bound then
      if o n then (.reserved true {a.vector with cap :=
        if cap ≤ bound / 2 ∧ cap * 2 > want then cap * 2 else want},n+1)
      else (.reserved false a.vector,n+1)
    else (.reserved false a.vector,n)) = _
  dsimp only [want,bound,cap]
  by_cases room : a.vector.elems.length + a.n ≤ a.vector.cap
  · simp only [choose,room,if_true]; rfl
  · by_cases fits : a.vector.elems.length + a.n ≤ Heap.limit a.width
    · cases o n <;> simp only [choose,room,fits,if_false,if_true,
        Bool.false_eq_true] <;> rfl
    · simp only [choose,room,fits,if_false]; rfl

theorem contract (ready : Ready p m k a) (o : Oracle) (n : Nat) :
    let d := choose a (o n)
    Heap.Post a.request (reply a d) ∧ n + d.asked.toNat = n + Heap.draws a.request := by
  obtain ⟨r,u,run,post,count⟩ := Heap.run_spec ready.pre o n
  rw [agrees] at run
  cases run
  exact ⟨post,count⟩

theorem policy (a : Site) (yes : Bool) :
    let d := choose a yes
    (d.asked = true ↔ a.vector.cap < a.vector.elems.length + a.n ∧
      a.vector.elems.length + a.n ≤ Heap.limit a.width) ∧
    (d.asked = true → d.ok = yes) ∧
    (d.grew = true → a.vector.cap < d.cap) ∧
    (d.grew = false → d.cap = a.vector.cap) := by
  cases yes <;> simp only [choose,Decision.grew] <;>
    split <;> (repeat' split) <;> simp_all <;> omega

/-- The two slots agree with the ordinary checked updates. -/
theorem replaces (ready : Ready p m k a) (d : Decision) (fresh : Nat) :
    (do
      let s ← m.live.store.replace a.root (a.value (name a d fresh) d.cap)
      let t ← s.replace a.dst (bit d.ok)
      return {t with retired := dead a d ++ t.retired}) = some (write m.live.store a d fresh) := by
  obtain ⟨_,dst,_⟩ := ready.blank
  have len := (List.getElem?_eq_some_iff.mp ready.source).choose
  have width := (List.getElem?_eq_some_iff.mp dst).choose
  have checks : ∀ t ∈ m.live.store.tickets, t.dst ≠ a.dst ∧ t.dst ≠ a.root := by
    intro t inside
    simpa using List.all_eq_true.mp ready.tickets t inside
  have root : m.live.store.tickets.filter (·.dst != a.root) = m.live.store.tickets :=
    List.filter_eq_self.mpr fun t h => bne_iff_ne.mpr (checks t h).2
  have target : m.live.store.tickets.filter (·.dst != a.dst) = m.live.store.tickets :=
    List.filter_eq_self.mpr fun t h => bne_iff_ne.mpr (checks t h).1
  simp [Store.replace,write,guard,len,width,root,target]

theorem slots (ready : Ready p m k a) (d : Decision) (fresh : Nat) :
    let t := write m.live.store a d fresh
    t.locals[a.dst]? = some (bit d.ok) ∧
    t.locals[a.root]? = some (a.value (name a d fresh) d.cap) ∧
    (∀ j, j ≠ a.root → j ≠ a.dst → t.locals[j]? = m.live.store.locals[j]?) ∧
    t.locals.length = m.live.store.locals.length ∧ t.tickets = m.live.store.tickets ∧
    t.retired = dead a d ++ m.live.store.retired := by
  obtain ⟨_,dst,_⟩ := ready.blank
  have len := (List.getElem?_eq_some_iff.mp ready.source).choose
  have width := (List.getElem?_eq_some_iff.mp dst).choose
  refine ⟨by simp [write,width],by simp [write,ready.separate.symm,len],?_,by simp [write],rfl,rfl⟩
  intro j src target
  simp [write,Ne.symm src,Ne.symm target]

theorem inventory (ready : Ready p m k a) (d : Decision) (fresh : Nat) (i : Nat) :
    (write m.live.store a d fresh).inventory.count i =
      m.live.store.inventory.count i + (if d.grew then [fresh] else []).count i := by
  obtain ⟨v,dst,free⟩ := ready.blank
  have after :
      (m.live.store.locals.set a.root (a.value (name a d fresh) d.cap))[a.dst]? = some v := by
    rw [List.getElem?_set_ne ready.separate,dst]
  have one := setCount (w := a.value (name a d fresh) d.cap) i ready.source
  have two := setCount (w := bit d.ok) i after
  have clean : (bit d.ok).owners = [] := by simp [bit,Raw.Full.Value.owners,Kind.owns]
  cases grew : d.grew <;>
    simp only [write,dead,name,grew,Bool.false_eq_true,if_false,if_true,Store.inventory,Store.ids,
      List.count_append,free,clean,Site.value,Raw.Full.Value.owners,Kind.owns,Option.toList_some,
      List.count_nil,List.nil_append] at one two ⊢ <;> omega

theorem typed (ready : Ready p m k a) (active : p.fns[m.live.fid]? = some f)
    (prior : Raw.Full.typed p f m.live.store = true) (post : Heap.Post a.request (reply a d))
    (fresh : Nat) : Raw.Full.typed p f (write m.live.store a d fresh) = true := by
  obtain ⟨g,_,_,_,_,idx,_,_,_,root,dst,_⟩ := ready.caller
  rw [active] at idx
  cases idx
  obtain ⟨slot,vector,other,len,_⟩ := slots ready d fresh
  simp only [Raw.Full.typed,Bool.and_eq_true,beq_iff_eq,Static.zipAll] at prior ⊢
  refine ⟨len.trans prior.1,?_⟩
  intro j x decl at' located
  by_cases target : j = a.dst
  · subst j
    rw [slot] at at'; cases at'
    simp only [destination,located] at dst
    split at dst <;> try contradiction
    rename_i found
    cases found
    rfl
  by_cases src : j = a.root
  · subst j
    rw [vector] at at'; cases at'
    simp only [getType,located,Option.bind_eq_bind,Option.bind_some] at root
    have ty : decl.ty = .Vec a.element := by
      split at root <;> try contradiction
      cases root
      assumption
    have wf : a.vector.elems.length ≤ d.cap ∧ d.cap ≤ Heap.usizeMax := post.1
    have size : d.cap < 2^64 := by unfold Heap.usizeMax at wf; omega
    have old := prior.2 _ _ _ ready.source located
    simp only [ty,Site.value,fits,Bool.and_eq_true,decide_eq_true_eq] at old ⊢
    exact ⟨⟨wf.1,size⟩,old.2⟩
  · rw [other j src target] at at'
    exact prior.2 j x decl at' located

#print axioms agrees
#print axioms contract
#print axioms policy
#print axioms replaces
#print axioms slots
#print axioms inventory
#print axioms typed
end Makoto.S1.HostReserve
