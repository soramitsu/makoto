import HostCellMinimumRun

/-! A positive requested length forces the first sender guard to
    accept. Compute the two prefix assignments in the actual nested
    store, including copies through the sender's live views. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open Raw (Advice Config Spine)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

open EchoReceive (put numberLive copy)

def zero : StmtKind := .Let 4 (.Use (.Const (.Int "0" .Usize)))
def test : StmtKind := .Let 5 (.Binary .Lt (.Copy 4) (.Copy 2))

structure Header where
  first : Span
  second : Span
  third : Span
  inv : List Clause
  dec : List Schema.Spec
  body : Raw.Block
  flag : Bool
  rest : Raw.Block

def Header.head (h : Header) : Raw.Block := [⟨test,2,h.third⟩]
def Header.loop (h : Header) : Raw.Loop := ⟨1,h.head,.Copy 5,h.inv,h.dec,h.body⟩
def Header.kind (h : Header) := StmtKind.While h.head (.Copy 5) h.inv h.dec h.body h.flag
def Header.code (h : Header) : Raw.Block := ⟨zero,0,h.first⟩ :: ⟨h.kind,1,h.second⟩ :: h.rest

def change (m : Mem) (i : Nat) (v : Raw.Full.Value) : Mem :=
  {m with calls := HostLive.Machine.put m.calls (put m.calls.live.store i v)}

structure Input (p : Schema.Program) (f : Func) (m : Mem) (k : Nat) : Prop where
  here : p.fns[m.calls.live.fid]? = some f
  views : m.calls.live.views = [1]
  pos : 0 < k
  amount : m.calls.live.store.locals[2]? = some (number k .Usize)
  slot4 : m.calls.live.store.locals[4]? = some Raw.Full.empty
  slot5 : m.calls.live.store.locals[5]? = some Raw.Full.empty

variable {p : Schema.Program} {m : Mem} {k i : Nat} {s : Store} {f : Func}
    {v : Raw.Full.Value} {h : Header}

private theorem set (free : s.locals[i]? = some Raw.Full.empty) (live : v.live = true) :
    Raw.Full.assign s ⟨i,[]⟩ v = some (put s i v) := by
  obtain ⟨inside,e⟩ := List.getElem?_eq_some_iff.mp free
  simp [Raw.Full.assign,Raw.Full.locate,Raw.Full.resolve,Raw.Full.get,Raw.Full.patch,live,e,Store.replace,put,
    guard,inside,Raw.Full.empty,Raw.Full.Value.owners,Raw.Full.Kind.owns]

def cleared (m : Mem) := change m 4 (number 0 .Usize)
def enabled (m : Mem) := change (cleared m) 5 (bit true)

theorem setup (ok : Input p f m k) :
    HostLive.Machine.perform p m zero = .ok {data := cleared m} := by
  have value : readOperand m.calls.live.store (.Const (.Int "0" .Usize)) =
      some (number 0 .Usize,m.calls.live.store) := by cbv
  have valid : ((Calls.touched zero).all fun l => !m.calls.live.views.contains l) = true := by rw [ok.views]; decide
  unfold zero at valid
  simp only [HostLive.Machine.perform,HostLive.Machine.marked,HostLive.Machine.ordinary,
    zero,Calls.perform,ok.here,valid,Calls.inside,Raw.Full.perform,
    compute,must,require,bind,Except.bind,value,pure,Except.pure,set ok.slot4 (numberLive ..)]
  rfl

theorem loop (ok : Input p f m k) (h : Header) :
    HostLive.Machine.perform p (cleared m) h.kind = .ok {data := cleared m} := by
  have fid : (cleared m).calls.live.fid = m.calls.live.fid := rfl
  simp only [HostLive.Machine.perform,HostLive.Machine.marked,HostLive.Machine.ordinary,
    Header.kind,Calls.perform,fid,ok.here,Calls.touched,Calls.inside,Raw.Full.perform,
    must,require,bind,Except.bind,pure,Except.pure]
  rfl

theorem compare (ok : Input p f m k) :
    HostLive.Machine.perform p (cleared m) test = .ok {data := enabled m} := by
  let s := (cleared m).calls.live.store
  have width := (List.getElem?_eq_some_iff.mp ok.slot4).1
  have left : s.locals[4]? = some (number 0 .Usize) := by
    simp [s,cleared,change,HostLive.Machine.put,put,width]
  have right : s.locals[2]? = some (number k .Usize) :=
    (EchoReceive.putOther (by decide : 4 ≠ 2)).trans ok.amount
  have free : s.locals[5]? = some Raw.Full.empty :=
    (EchoReceive.putOther (by decide : 4 ≠ 5)).trans ok.slot5
  have val : Raw.Full.binary .Lt (number 0 .Usize) (number k .Usize) = .ok (bit true) := by
    change Except.ok (bit (decide ((0 : Int) < k))) = _
    simp [ok.pos]
  have op : Raw.Full.perform f s test = .ok {data := put s 5 (bit true)} := by
    rw [test,Raw.Full.perform,compute,copy left (numberLive ..) (EchoReceive.numberFree ..)]
    simp only [must,bind,Except.bind,copy right (numberLive ..) (EchoReceive.numberFree ..),val,
      pure,Except.pure,set free (EchoReceive.bitLive _)]
  have fid : (cleared m).calls.live.fid = m.calls.live.fid := rfl
  have views : (cleared m).calls.live.views = [1] := ok.views
  have valid : ((Calls.touched test).all fun l => !(cleared m).calls.live.views.contains l) = true := by rw [views]; decide
  unfold test at valid
  unfold s test at op
  simp only [HostLive.Machine.perform,HostLive.Machine.marked,HostLive.Machine.ordinary,
    test,Calls.perform,fid,ok.here,valid,Calls.inside,op,
    must,require,bind,Except.bind,pure,Except.pure]
  rfl

theorem taken (ok : Input p f m k) :
    (HostLive.Machine.engine emptyObs).branch (enabled m) (.Copy 5) =
      .ok {data := enabled m,advice := {condition := true}} := by
  have width := (List.getElem?_eq_some_iff.mp ok.slot5).1
  have here : (enabled m).calls.live.store.locals[5]? = some (bit true) := by
    simp [enabled,cleared,change,HostLive.Machine.put,put,width]
  simp only [HostLive.Machine.engine,HostLive.Machine.ordinary,Calls.branch,Calls.moved,
    Raw.Full.branch,copy here (EchoReceive.bitLive _) (EchoReceive.bitFree _),
    must,require,bind,Except.bind,pure,Except.pure]
  rfl

#print axioms setup
#print axioms loop
#print axioms compare
#print axioms taken
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum
