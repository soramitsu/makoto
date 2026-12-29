import HostCellMinimumSource

/-! For a nonempty byte prefix, both tests in frame's initial
    loop head take the true branch. Reconstruct each fresh local
    from the original argument store. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open Raw (Advice Config Spine)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

namespace Frame
open EchoReceive (put numberLive numberFree copy putOther bitLive bitFree)

structure Shape where
  a : Span
  b : Span
  c : Span
  d : Span
  e : Span
  f : Span
  g : Span
  no : Raw.Block
  inv : List Clause
  dec : List Schema.Spec
  body : Raw.Block
  flag : Bool
  rest : Raw.Block

def Shape.yes (h : Shape) : Raw.Block :=
  [⟨.Let 6 (.Binary .Lt (.Copy 2) (.Copy 1)),5,h.f⟩,⟨.Let 5 (.Use (.Copy 6)),6,h.g⟩]
def Shape.head (h : Shape) : Raw.Block :=
  [⟨.Let 3 (.Len ⟨0,[]⟩),2,h.c⟩,⟨.Let 4 (.Binary .Lt (.Copy 2) (.Copy 3)),3,h.d⟩,
    ⟨.If (.Copy 4) h.yes h.no,4,h.e⟩]
def Shape.loop (h : Shape) : Raw.Loop := ⟨1,h.head,.Copy 5,h.inv,h.dec,h.body⟩
def Shape.kind (h : Shape) := StmtKind.While h.head (.Copy 5) h.inv h.dec h.body h.flag
def Shape.code (h : Shape) : Raw.Block :=
  ⟨.Let 2 (.Use (.Const (.Int "0" .Usize))),0,h.a⟩ :: ⟨h.kind,1,h.b⟩ :: h.rest

def shape : Raw.Block → Option Shape
  | ⟨.Let 2 (.Use (.Const (.Int "0" .Usize))),0,a⟩ ::
    ⟨.While [⟨.Let 3 (.Len ⟨0,[]⟩),2,c⟩,⟨.Let 4 (.Binary .Lt (.Copy 2) (.Copy 3)),3,d⟩,
      ⟨.If (.Copy 4) [⟨.Let 6 (.Binary .Lt (.Copy 2) (.Copy 1)),5,f⟩,
        ⟨.Let 5 (.Use (.Copy 6)),6,g⟩] no,4,e⟩] (.Copy 5) inv dec body flag,1,b⟩ :: rest =>
    some ⟨a,b,c,d,e,f,g,no,inv,dec,body,flag,rest⟩
  | _ => none

theorem source {code : Raw.Block} {h : Shape} (ok : shape code = some h) : code = h.code := by
  unfold shape at ok
  split at ok <;> try contradiction
  cases ok; rfl

structure Initial (p : Schema.Program) (f : Func) (m : Mem) (xs : List Int) : Prop where
  here : p.fns[m.calls.live.fid]? = some f
  views : m.calls.live.views = [0]
  positive : 0 < xs.length
  bytes : m.calls.live.store.locals[0]? = some (EchoParse.input xs)
  size : m.calls.live.store.locals[1]? = some (number 4096 .Usize)
  blank : ∀ i, 2 ≤ i → i ≤ 6 → m.calls.live.store.locals[i]? = some Raw.Full.empty

def zeros (m : Mem) := change m 2 (number 0 .Usize)
def length (m : Mem) (xs : List Int) := change (zeros m) 3 (number xs.length .Usize)
def first (m : Mem) (xs : List Int) := change (length m xs) 4 (bit true)
def second (m : Mem) (xs : List Int) := change (first m xs) 6 (bit true)
def valid (m : Mem) (xs : List Int) := change (second m xs) 5 (bit true)

variable {p : Schema.Program} {f : Func} {m : Mem} {xs : List Int} {s : Store}
    {i j : Nat} {v : Raw.Full.Value} {rv : Schema.Rvalue} {n : Nat}

private theorem set (free : s.locals[i]? = some Raw.Full.empty) (live : v.live = true) :
    Raw.Full.assign s ⟨i,[]⟩ v = some (put s i v) := by
  obtain ⟨inside,e⟩ := List.getElem?_eq_some_iff.mp free
  simp [Raw.Full.assign,Raw.Full.locate,Raw.Full.resolve,Raw.Full.get,Raw.Full.patch,live,e,
    Store.replace,put,guard,inside,Raw.Full.empty,Raw.Full.Value.owners,Raw.Full.Kind.owns]

theorem assigned (m : Mem) (i : Nat) (v : Raw.Full.Value)
    (free : m.calls.live.store.locals[i]? = some Raw.Full.empty) :
    (change m i v).calls.live.store.locals[i]? = some v := by
  have width := (List.getElem?_eq_some_iff.mp free).1
  simp [change,HostLive.Machine.put,put,width]

theorem write (who : p.fns[m.calls.live.fid]? = some f) (views : m.calls.live.views = [0])
    (fresh : m.calls.live.store.locals[i]? = some Raw.Full.empty)
    (safe : ((Calls.touched (.Let i rv)).all fun l => ![0].contains l) = true)
    (value : compute m.calls.live.store rv = .ok (v,m.calls.live.store))
    (live : v.live = true) :
    HostLive.Machine.perform p m (.Let i rv) = .ok {data := change m i v} := by
  rw [← views] at safe
  simp only [HostLive.Machine.perform,HostLive.Machine.marked,HostLive.Machine.ordinary,
    Calls.perform,who,safe,Calls.inside,Raw.Full.perform,value,must,require,bind,Except.bind,
    pure,Except.pure,set fresh live]
  rfl

theorem less (left : s.locals[i]? = some (number 0 .Usize))
    (right : s.locals[j]? = some (number n .Usize)) (positive : 0 < n) :
    compute s (.Binary .Lt (.Copy i) (.Copy j)) = .ok (bit true,s) := by
  have val : Raw.Full.binary .Lt (number 0 .Usize) (number n .Usize) = .ok (bit true) := by
    change Except.ok (bit (decide ((0 : Int) < n))) = _
    simp [positive]
  rw [compute,copy left (numberLive ..) (EchoReceive.numberFree ..)]
  simp only [must,bind,Except.bind,copy right (numberLive ..) (EchoReceive.numberFree ..),val]
  rfl

theorem initial (ok : Initial p f m xs) :
    HostLive.Machine.perform p m (.Let 2 (.Use (.Const (.Int "0" .Usize)))) =
      .ok {data := zeros m} := by
  apply write ok.here ok.views (ok.blank _ (by decide) (by decide)) (by decide) _ (numberLive ..)
  have c : readOperand m.calls.live.store (.Const (.Int "0" .Usize)) =
      some (number 0 .Usize,m.calls.live.store) := by cbv
  rw [compute,c]; rfl

theorem beginLoop (ok : Initial p f m xs) (h : Shape) :
    HostLive.Machine.perform p (zeros m) h.kind = .ok {data := zeros m} := by
  have fid : (zeros m).calls.live.fid = m.calls.live.fid := rfl
  simp only [HostLive.Machine.perform,HostLive.Machine.marked,HostLive.Machine.ordinary,
    Shape.kind,Calls.perform,fid,ok.here,Calls.touched,Calls.inside,Raw.Full.perform,
    must,require,bind,Except.bind,pure,Except.pure]
  rfl

theorem bytes (ok : Initial p f m xs) :
    HostLive.Machine.perform p (zeros m) (.Let 3 (.Len ⟨0,[]⟩)) =
      .ok {data := length m xs} := by
  have input : (zeros m).calls.live.store.locals[0]? = some (EchoParse.input xs) :=
    (putOther (by decide : 2 ≠ 0)).trans ok.bytes
  have fresh : (zeros m).calls.live.store.locals[3]? = some Raw.Full.empty :=
    (putOther (by decide : 2 ≠ 3)).trans (ok.blank 3 (by decide) (by decide))
  refine write (m := zeros m) ok.here ok.views fresh (by decide) ?_ (numberLive ..)
  simp [compute,rowAt,Raw.Full.cut,Raw.Full.locate,Raw.Full.resolve,Raw.Full.get,input,
    EchoParse.input,Raw.Full.Value.kind,Raw.Full.Value.children,Raw.Full.Kind.row,guard,
    bind,Except.bind,must,pure,Except.pure]

#print axioms source
#print axioms initial
#print axioms beginLoop
#print axioms bytes
end Frame
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum
