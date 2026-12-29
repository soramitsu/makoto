import HostCellFiniteParkTask
import HostCellFiniteFinish

/-! At the second poll, both temporary destinations still contain the
    results of the first poll. Overwrite them only after checking their
    old values, the counter handle and the original accepted count. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Park.Recheck
open Schema Raw.Full Raw.Full.Goal SharedCells HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def limit : Raw.Budget := ⟨138,3⟩
def sites : List Nat := [73,0,67,67,0,67]

def save (p : Schema.Program) (v : Start) : EchoCounter.K Start :=
  WorkerTurn.save v (Raw.step Raw.machine p limit {} v.ctrl).state v.data.host

def loaded (p : Schema.Program) (v : Start) := save p v 46 (EchoCounter.word 1)

def retry (p : Schema.Program) (f : Func) (u : Start) : Option (Start × Start) := do
  let v ← runPathAt limit p f sites (Park.resume p limit u)
  guard (Detach.fetch v && v.ctrl.ticks == 131 &&
    (store v).locals[46]? == some (EchoCounter.word 0) &&
    (store v).locals[47]? == some (bit false) &&
    (store v).locals[22]? == some (EchoCounter.word 1))
  let e := Raw.step Raw.machine p limit {} v.ctrl
  guard (e.status == .running && e.state.ticks == 132)
  let q ← runPathAt limit p f Detach.compareSites (loaded p v)
  guard ((store q).locals[46]? == some (EchoCounter.word 1) &&
    (store q).locals[47]? == some (bit true) && q.ctrl.ticks == 134)
  return (v,q)

variable {p : Schema.Program} {f : Func} {g a u v q : Start}

structure Repeated (p : Schema.Program) (f : Func) (u v q : Start) : Prop where
  path : ∀ o, RouteAt limit p f o sites (Park.resume p limit u) v
  atPoll : v.ctrl.ticks = 131
  old : (store v).locals[46]? = some (EchoCounter.word 0) ∧
    (store v).locals[47]? = some (bit false)
  accepted : (store v).locals[22]? = some (EchoCounter.word 1)
  load : ∃ w tail stmt next, v.ctrl.live.stack = .block w :: tail ∧
    Raw.machine.fetch w = some (stmt,next) ∧ v.aux 17 = some (.shared (.atomic 2)) ∧
    EchoCounter.recognize stmt = some .poll ∧
    (EchoCounter.request (EchoCounter.refs .poll cells.mu cells.atom) 3 stmt (save p v) : Option Act) =
      some (.atomic 2 3 (EchoCounter.op .poll (save p v)))
  go : (Raw.step Raw.machine p limit {} v.ctrl).status = .running
  ticks : (loaded p v).ctrl.ticks = 132
  assigned : Raw.Full.assign (store v) ⟨46,[]⟩ (EchoCounter.word 1) = some (store (loaded p v))
  comparison : EchoCounter.decision f (store v) 1 = .ok true
  ran : ∀ o, RouteAt limit p f o Detach.compareSites (loaded p v) q
  answer : (store q).locals[46]? = some (EchoCounter.word 1) ∧
    (store q).locals[47]? = some (bit true)
  now : q.ctrl.ticks = 134
  frame : q.aux = fixed
  free : Separate q

theorem repeated (cut : Detach.Cutoff p f g 0 a u) (frame : g.aux = fixed)
    (free : hole u 48 = true) (ran : retry p f u = some (v,q)) :
    Repeated p f u v q := by
  obtain ⟨_,_,prior,_⟩ := (cut.first grant).result
  obtain ⟨_,apart,after,_⟩ := (cut.pop grant).result
  have aux : u.aux = fixed := (after.trans prior).trans frame
  have sep : Separate (Park.resume p limit u) := by
    intro i live
    have ne : i ≠ 48 := by
      rintro rfl
      change (u.aux 48).isSome = true at live
      rw [aux] at live
      contradiction
    exact ((Park.installed free p limit).2.2.1 i ne).trans (apart i live)
  simp only [retry,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
  obtain ⟨v,path,_,⟨⟨⟨⟨fetch,start⟩,old⟩,flag⟩,count⟩,_,⟨go,tick⟩,q,last,_,
    ⟨⟨answer,yes⟩,now⟩,rfl,rfl⟩ := ran
  have first := tracedAt (q := Park.resume p limit u) aux sep path
  obtain ⟨_,apartV,held,_⟩ := (first grant).result
  have fixedV : v.aux = fixed := held.trans aux
  have dest : EchoCounter.writable (store v) 46 := ⟨_,old,EchoCounter.wordFree 0⟩
  have test : EchoCounter.writable (store v) 47 := ⟨_,flag,EchoCounter.bitFree false⟩
  obtain ⟨assign,_,other⟩ := EchoCounter.installed dest (EchoCounter.wordLive 1)
  have valid : Separate (loaded p v) := by
    intro i live
    have ne : i ≠ 46 := by
      rintro rfl
      change (v.aux 46).isSome = true at live
      rw [fixedV] at live
      contradiction
    exact (other i ne).trans (apartV i live)
  have second := tracedAt (q := loaded p v) fixedV valid last
  obtain ⟨_,apartQ,endFrame,_⟩ := (second grant).result
  refine ⟨first,start,⟨old,flag⟩,count,?_,go,tick,assign,
    EchoCounter.guardResult f 1 count dest test,second,⟨answer,yes⟩,now,endFrame.trans fixedV,apartQ⟩
  unfold Detach.fetch at fetch
  split at fetch <;> try contradiction
  rename_i w tail stack handle
  simp only [Option.any_eq_true,Prod.exists,decide_eq_true_eq] at fetch
  obtain ⟨stmt,next,read,recognized⟩ := fetch
  refine ⟨w,tail,stmt,next,stack,read,handle,recognized,?_⟩
  have found : EchoCounter.resolve (EchoCounter.refs .poll cells.mu cells.atom) 3 stmt =
      some (.poll,2) := EchoCounter.identified recognized cells.mu 3 (by decide : 0 < 2)
  rw [EchoCounter.request,found]
  rfl

#print axioms repeated
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Park.Recheck
