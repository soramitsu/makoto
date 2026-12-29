import HostCellMinimumProgram

/-! The parser borrows only local 0. On every iteration the scratch
    locals may be overwritten, including the checked index temporary. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open EchoReceive (put numberLive numberFree copy bitLive bitFree)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {m u : Mem} {xs : List Int}
    {i j k : Nat} {v : Raw.Full.Value} {rv : Schema.Rvalue} {b : Bool} {s : Store}


abbrev slot (m : Mem) (i : Nat) := m.calls.live.store.locals[i]?
abbrev word (n : Nat) := number n .Usize

structure Slots (p : Schema.Program) (f : Func) (m : Mem) : Prop where
  who : p.fns[m.calls.live.fid]? = some f
  views : m.calls.live.views = [0]
  bound : Raw.Full.checked f 7 = true
  writable : Calls.writable f 2 = true
  room : ∀ l, 2 ≤ l → l ≤ 13 → ∃ x, slot m l = some x ∧ x.owners = []

theorem other (ne : i ≠ j) : slot (change m i v) j = slot m j :=
  EchoReceive.putOther ne

theorem Slots.set (ok : Slots p f m) (free : v.owners = []) (i : Nat) :
    Slots p f (change m i v) := by
  refine ⟨ok.who,ok.views,ok.bound,ok.writable,?_⟩
  intro j lo hi
  obtain ⟨x,found,owner⟩ := ok.room j lo hi
  by_cases eq : i = j
  · subst i
    have width := (List.getElem?_eq_some_iff.mp found).1
    exact ⟨v,by simp [slot,change,HostLive.Machine.put,put,width],free⟩
  · exact ⟨x,(other eq).trans found,owner⟩

theorem Slots.here (ok : Slots p f m) (lo : 2 ≤ i) (hi : i ≤ 13) (v : Raw.Full.Value) :
    slot (change m i v) i = some v := by
  obtain ⟨x,found,_⟩ := ok.room i lo hi
  have width := (List.getElem?_eq_some_iff.mp found).1
  simp [slot,change,HostLive.Machine.put,put,width]

theorem Slots.assign (ok : Slots p f m) (lo : 2 ≤ i) (hi : i ≤ 13) (live : v.live = true) :
    Raw.Full.assign m.calls.live.store ⟨i,[]⟩ v = some (put m.calls.live.store i v) := by
  obtain ⟨x,found,own⟩ := ok.room i lo hi
  obtain ⟨inside,e⟩ := List.getElem?_eq_some_iff.mp found
  simp [Raw.Full.assign,Raw.Full.locate,Raw.Full.resolve,Raw.Full.get,Raw.Full.patch,live,e,own,
    Store.replace,put,guard,inside]

theorem Slots.write (ok : Slots p f m) (lo : 2 ≤ i) (hi : i ≤ 13)
    (safe : ((Calls.touched (.Let i rv)).all fun l => ![0].contains l) = true)
    (value : compute m.calls.live.store rv = .ok (v,m.calls.live.store))
    (live : v.live = true) :
    HostLive.Machine.perform p m (.Let i rv) = .ok {data := change m i v} := by
  rw [← ok.views] at safe
  simp only [HostLive.Machine.perform,HostLive.Machine.marked,HostLive.Machine.ordinary,
    Calls.perform,ok.who,safe,Calls.inside,Raw.Full.perform,value,must,require,bind,Except.bind,
    pure,Except.pure,ok.assign lo hi live]
  rfl

theorem Slots.choose (ok : Slots p f m) (hit : slot m i = some (bit b)) (yes no : Raw.Block) :
    HostLive.Machine.perform p m (.If (.Copy i) yes no) =
      .ok {data := m,advice := {condition := b}} := by
  simp only [HostLive.Machine.perform,HostLive.Machine.marked,HostLive.Machine.ordinary,
    Calls.perform,ok.who,Calls.touched,Calls.inside,Raw.Full.perform,Raw.Full.branch,
    copy hit (bitLive _) (bitFree _),must,require,bind,Except.bind,pure,Except.pure]
  rfl

theorem decideHead (hit : slot m 5 = some (bit b)) :
    (HostLive.Machine.engine emptyObs).branch m (.Copy 5) =
      .ok {data := m,advice := {condition := b}} := by
  simp only [HostLive.Machine.engine,HostLive.Machine.ordinary,Calls.branch,Calls.moved,
    Raw.Full.branch,copy hit (bitLive _) (bitFree _),must,require,bind,Except.bind,pure,Except.pure]
  rfl

#print axioms Slots.set
#print axioms Slots.write
#print axioms Slots.choose
#print axioms decideHead
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
