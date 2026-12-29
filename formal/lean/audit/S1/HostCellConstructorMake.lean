import HostCellConstructorValue

/-! Move the checked payload into a fresh registry entry. Reserved
    handles occupy empty ordinary slots. The operation spends one
    tick and neither reads an allocation answer nor advances the tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

structure Request where
  atSite : Site
  cell : Tasks.Cell Raw.Full.Value
  rest : Store

variable {p : Schema.Program} {b : Raw.Budget} {obs : Machine.Obs} {q : Node obs}
    {j : Site} {f g : Func} {i tag : Nat} {v : Raw.Full.Value} {t : Store}
    {d : Request}

def make (p : Schema.Program) (b : Raw.Budget) (q : Node obs) : Option Request := do
  let j ← current q
  let (f,g) ← caller p b q j
  let (v,t) ← readOperand (store q) j.arg
  let cell ← accepts p q f g j v
  guard (Calls.shape p (HostLive.Machine.put q.data.host.calls t))
  return ⟨j,cell,t⟩

def ticket (d : Request) (id : Nat) : Handle := ⟨id,d.cell.kind,d.cell.tag⟩

def registered (p : Schema.Program) (b : Raw.Budget) (q : Node obs) (d : Request)
    (id : Nat) : Node obs :=
  ⟨next p b q, HostBox.commit q.data ⟨d.rest,q.data.next,q.data.stock⟩,
    setSlot q.aux d.atSite.dst (some (raw (ticket d id)))⟩

structure Ready (p : Schema.Program) (b : Raw.Budget) (q : Node obs) (d : Request) : Prop where
  source : ∃ f g, Called p b q d.atSite f g ∧ Payload p q f g d.atSite d.cell.value d.cell
  read : readOperand (store q) d.atSite.arg = some (d.cell.value,d.rest)
  shape : Calls.shape p (HostLive.Machine.put q.data.host.calls d.rest) = true
  clean : ∀ i : Nat, (store q).locals[i]? = some Raw.Full.empty → d.rest.locals[i]? = some Raw.Full.empty
  consumed : ∀ i, d.atSite.arg = .Move i → (store q).locals[i]? = some d.cell.value ∧
    d.rest.locals[i]? = some Raw.Full.empty

private theorem moved (ok : readOperand (store q) (.Move i) = some (v,t)) :
    (store q).locals[i]? = some v ∧ t.locals[i]? = some Raw.Full.empty ∧
      ∀ a, a ≠ i → t.locals[a]? = (store q).locals[a]? := by
  simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Store.replace,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨x,load,_,⟨_,lt,rfl⟩,rfl,rfl⟩ := ok
  simp only [Raw.Full.load,locate,resolve,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Option.pure_def,Option.some.injEq,Prod.exists,Prod.mk.injEq] at load
  obtain ⟨_,_,_,⟨_,root,_,rfl,_,got,_,_,rfl⟩,_,_,rfl⟩ := load
  simp [Raw.Full.get] at got
  rw [got] at root
  exact ⟨root,by simp [lt],fun a ne => by simp [Ne.symm ne]⟩

theorem prepared (ok : make p b q = some d) : Ready p b q d := by
  simp only [make,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Prod.exists,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨j,read,f,g,decl,v,t,load,cell,accepted,_,shape,rfl⟩ := ok
  have item := payload accepted
  rw [← item.value] at load
  refine ⟨⟨f,g,called read decl,by change Payload p q f g j cell.value cell; rw [item.value]; exact item⟩,load,shape,?_,?_⟩
  · intro a empty
    obtain ⟨_,_,_,info⟩ := item.layout
    cases kind : cell.kind <;> rw [kind] at info
    case mutex =>
      obtain ⟨_,_,i,arg,_⟩ := info
      rw [arg] at load
      obtain ⟨_,gone,other⟩ := moved load
      by_cases eq : a = i
      · subst a; exact gone
      · exact (other a eq).trans empty
    case atomic =>
      obtain ⟨_,_,_,word,arg⟩ := info
      rw [arg] at load
      simp only [readOperand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at load
      obtain ⟨_,_,_,rfl⟩ := load
      exact empty
  · intro i arg
    change j.arg = _ at arg
    rw [arg] at load
    exact ⟨(moved load).1,(moved load).2.1⟩

theorem Ready.separate (h : Ready p b q d) (ok : Separate q) (id : Nat) :
    Separate (registered p b q d id) := by
  intro i live
  change d.rest.locals[i]? = _
  apply h.clean
  by_cases eq : i = d.atSite.dst
  · subst i
    obtain ⟨_,_,call,_⟩ := h.source
    exact eq_of_beq (Bool.and_eq_true_iff.mp call.free).1
  exact ok i (by simpa only [registered,setSlot,if_neg eq] using live)

theorem Ready.atSlot (h : Ready p b q d) (id : Nat) :
    let u := registered p b q d id
    u.aux d.atSite.dst = some (raw (ticket d id)) ∧
    (store u).locals[d.atSite.dst]? = some Raw.Full.empty ∧
    Calls.shape p u.data.host.calls = true ∧
    u.data.host.calls.saved = q.data.host.calls.saved ∧
    u.data.host.world = q.data.host.world ∧ u.data.host.tape = q.data.host.tape ∧
    u.data.next = q.data.next ∧ u.data.stock = q.data.stock ∧
    ∀ k, k ≠ d.atSite.dst → u.aux k = q.aux k := by
  obtain ⟨_,_,call,_⟩ := h.source
  exact ⟨by simp [registered,setSlot],h.clean _ (eq_of_beq (Bool.and_eq_true_iff.mp call.free).1),
    h.shape,rfl,rfl,rfl,rfl,rfl,fun k ne => by simp [registered,setSlot,ne]⟩

#print axioms prepared
#print axioms Ready.separate
#print axioms Ready.atSlot

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
