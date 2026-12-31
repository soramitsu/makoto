import HostHeapVecPackage

/-! Track one vector made by VecNew. Each move transfers its empty
    contents. A successful reservation can change its name and capacity
    but cannot append, remove or replace an element. -/
namespace Makoto.S1.HostReserve.StaticVec.Elements
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def OnlyStorage (v : Full.Value) := ∃ id cap, v = .node (.vec id cap) []

def Held (s : Store) (root : Option Nat) :=
  ∀ j, root = some j → storage s j = true ∧ ∃ v, s.locals[j]? = some v ∧ OnlyStorage v

def transfers : StmtKind → Bool
  | .Drop _ => false
  | _ => true

variable {obs : Obs} {p : Schema.Program} {f : Func} {s : Memory obs}
    {b : Raw.Budget} {c : Config Window} {x next : Window} {op : StmtKind}
    {site : Nat} {loc : Span} {st u : Static.St} {root : Option Nat} {j : Nat}

theorem retained {a : Site} {l i : Nat} {o : Schema.Operand} {m : Calls.State}
    (before : Held m.live.store (some j))
    (prep : HostReserve.prepare p m (kind l i j o) = some a) :
    a.vector.elems = [] := by
  obtain ⟨v,slot,old,cap,rfl⟩ := (before j rfl).2
  have current := (HostReserve.prepared prep).source
  obtain ⟨_,_,_,_,call,_⟩ := (HostReserve.prepared prep).caller
  simp only [kind,StmtKind.Call.injEq,Option.some.injEq,List.cons.injEq,Arg.Mut.injEq,
    Schema.Place.mk.injEq] at call
  have eq : j = a.root := call.2.2.1.1.1
  rw [eq,current,Site.value] at slot
  exact (Full.Value.node.inj (Option.some.inj slot)).2

theorem step
    (live : StaticSite.Frame p f (Calls.viewsOf f) st s.host.calls)
    (closed : Static.Closed p f) (sync : Calls.Synced b c s.host.calls)
    (stock : 0 < s.stock.length) (top : c.live.stack = [.block x])
    (found : machine.fetch x = some (⟨op,site,loc⟩,next))
    (ok : Line.edge p f st root op = some (u,j)) (allowed : transfers op = true)
    (prior : Held s.host.calls.live.store root) (time : c.ticks < b.steps)
    (oracle : Oracle) (n : Nat) :
    ∃ t : Memory obs, drive machine (HostReserve.engine obs oracle) p f b (n+1) c s =
        (drive machine (HostReserve.engine obs oracle) p f b n
          (Stack.resume c next [] 1) t).before {data := t} ∧
      t.host.calls = Machine.put s.host.calls t.host.calls.live.store ∧
      StaticSite.Frame p f (Calls.viewsOf f) u t.host.calls ∧
      Calls.Fixed p f s.host.calls.live.store t.host.calls.live.store ∧
      Held t.host.calls.live.store (some j) ∧ s.stock.length ≤ t.stock.length+1 := by
  rcases Line.edgeCases ok with ⟨i,rfl,start⟩ | ⟨src,rfl,rfl,pass⟩ |
    ⟨l,i,o,rfl,rfl,quiet,done⟩ | ⟨rfl,_,_⟩
  · obtain ⟨t,ran,frame,fixed,empty,plan⟩ := buildStep closed live start oracle
    have event : Raw.step machine p b {} c = ⟨.next,.running,Stack.resume c next [] 1⟩ := by
      rw [Static.fetched' top found time rfl,plan]
      rfl
    refine ⟨update s t,Stack.proceed top found time ran frame.shape event f n,rfl,frame,fixed,
      ?_,Nat.le_succ _⟩
    change Held t (some j)
    intro index same
    cases Option.some.inj same
    exact ⟨by unfold storage;rw [empty];rfl,_,empty,none,0,rfl⟩
  · obtain ⟨t,ran,frame,fixed,placed⟩ := moveStep closed live pass oracle
    have event : Raw.step machine p b {} c = ⟨.next,.running,Stack.resume c next [] 1⟩ := by
      rw [Static.fetched' top found time rfl]
      rfl
    refine ⟨update s t,Stack.proceed top found time ran frame.shape event f n,rfl,frame,fixed,
      ?_,Nat.le_succ _⟩
    change Held t (some j)
    intro index same
    cases Option.some.inj same
    obtain ⟨names,v,old,elems⟩ := prior src rfl
    exact ⟨by unfold storage at names ⊢;rw [placed];exact names,v,placed.trans old,elems⟩
  · obtain ⟨a,id,ids,_,prep,ran,_,_,frame,fixed,named,_,_,cost,_,_,_,_,vec⟩ :=
      driveReserve live closed sync stock top found done quiet (prior j rfl).1 time oracle f n
    refine ⟨HostReserve.apply oracle s a id ids,ran,rfl,frame,fixed,?_,cost⟩
    intro index same
    cases Option.some.inj same
    exact ⟨named,_,vec,_,_,by unfold Site.value;rw [retained prior prep]⟩
  contradiction

#print axioms retained
#print axioms step
end Makoto.S1.HostReserve.StaticVec.Elements
