import EchoClosure
import HostScalarReady
import ThreadQuestions

/-! Locate the real WithLock in the worker's loop and reconstruct the
    suspended continuation and the two shared word arguments. The table
    of shared handles is the one received by the worker closure. -/
namespace Makoto.S1.HostLive.EchoLockStep
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6144

structure Point where
  body : Block
  loop : Raw.Loop

def position (f : Func) : Option Point := do
  let body ← f.body
  let w ← body[3]?
  let .While head cond invs decr code _ := w.kind | none
  guard (w.site == 3)
  return ⟨body,⟨3,head,cond,invs,decr,code⟩⟩

def Point.cur (x : Point) : Window := ⟨x.loop.body,16⟩
def Point.tail (x : Point) : Spine Window := [.loop x.loop .body false,.block ⟨x.body,4⟩]
def Point.atLock (x : Point) : Spine Window := .block x.cur :: x.tail

def Point.scope (x : Point) (p : Schema.Program) (f : Func) : Bool :=
  FixedSlots.region p f (machine.rest x.cur) &&
  FixedSlots.region p f x.loop.head && FixedSlots.away f (FixedSlots.operand x.loop.cond) &&
  FixedSlots.region p f x.loop.body &&
  FixedSlots.closes p f (FixedSlots.roots f) (machine.rest ⟨x.body,4⟩)

def wordAt (f : Func) (l : Nat) : Bool :=
  f.locals[l]?.any fun d => decide (d.ty = .Int .U64)

def worker (i j tag : Nat) (s : Store) :=
  EchoShared.frame (EchoShared.worker (EchoShared.mutexHandle i) (EchoShared.counter j tag)) s

def slots (i j tag : Nat) :=
  EchoClosure.handles (EchoShared.mutexHandle i) (EchoShared.counter j tag)

structure Site (p : Schema.Program) (f : Func) (x : Point) (stmt : Stmt) (next : Window) : Prop where
  fn : p.fns[7]? = some f
  shared : EchoShared.check p = true
  closure : EchoClosure.check p = true
  place : position f = some x
  cursor : EchoLock.window p = some x.cur
  fetched : machine.fetch x.cur = some (stmt,next)
  exactSite : EchoLock.site stmt = true
  shape : x.scope p f = true
  got : wordAt (ThreadQuestions.erase p f) 16 = true
  put : wordAt (ThreadQuestions.erase p f) 17 = true

def check (p : Schema.Program) : Bool :=
  EchoShared.check p && EchoClosure.check p && p.fns[7]?.any fun f =>
    wordAt (ThreadQuestions.erase p f) 16 && wordAt (ThreadQuestions.erase p f) 17 &&
      (position f).any fun x => x.scope p f &&
      (machine.fetch x.cur).any fun (stmt,_) => EchoLock.site stmt

variable {p : Schema.Program} {f : Func} {x : Point} {stmt : Stmt} {next : Window}
  {st : Static.St} {s : Store} {i j tag : Nat}

theorem verified (ok : check p = true) : ∃ f x stmt next, Site p f x stmt next := by
  simp only [check,Bool.and_eq_true,Option.any_eq_true,Prod.exists] at ok
  obtain ⟨⟨shared,closure⟩,f,fn,⟨got,put⟩,x,point,shape,stmt,next,fetch,site⟩ := ok
  refine ⟨f,x,stmt,next,fn,shared,closure,point,?_,fetch,site,shape,got,put⟩
  simp only [position,Option.bind_eq_bind,Option.bind_eq_some_iff] at point
  obtain ⟨body,found,w,head,h⟩ := point
  split at h <;> try contradiction
  rename_i eq
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,rfl⟩ := h
  simp [EchoLock.window,fn,found,head,eq,Point.cur]

theorem Site.active (atSite : Site p f x stmt next) (i j tag : Nat) :
    FixedSlots.Active p f (slots i j tag) x.atLock := by
  obtain ⟨_,g,_,_,_,_,idx,_,_,_,supported,_⟩ :=
    EchoClosure.forward (m := EchoShared.mutexHandle i) (a := EchoShared.counter j tag)
      atSite.closure rfl rfl 0 0
  rw [atSite.fn] at idx
  cases idx
  have h := atSite.shape
  simp only [Point.scope,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨head,header⟩,cond⟩,body⟩,tail⟩ := h
  exact ⟨_,.block head (.loop ⟨header,cond,body⟩ (.bottom tail)),supported⟩

theorem word {l : Nat} (known : wordAt f l = true) (model : Static.Models p f st s)
    (ready : st.ready ⟨l,[]⟩ = true) :
    ∃ v, load s ⟨l,[]⟩ = some v ∧ fits p false 64 (.Int .U64) v = true := by
  obtain ⟨d,decl,ty⟩ := (Option.any_eq_true ..).mp known
  have place : Static.place p f st ⟨l,[]⟩ = some (.Int .U64) := by
    simp [Static.place,decl,of_decide_eq_true ty,Static.follow]
  obtain ⟨_,_,_,v,_,_,_,found,_,typed,_⟩ := Static.complete' model place ready
  exact ⟨v,by simp [load,found,Static.hasLive typed,guard],Static.hasFits (by rfl) typed⟩

theorem Site.capture (atSite : Site p f x stmt next) (pos : 0 < i) (j tag : Nat)
    (model : Static.Models p (ThreadQuestions.erase p f) st s)
    (left : st.ready ⟨16,[]⟩ = true) (right : st.ready ⟨17,[]⟩ = true) :
    ∃ got put, EchoLock.capture p stmt (worker i j tag s) = some ⟨i,got,put⟩ ∧
      Calls.lend p (fun _ => false) s 1 [⟨1,.Ref⟩,⟨2,.Ref⟩]
        [.Shared ⟨16,[]⟩,.Shared ⟨17,[]⟩] =
        some ([got,put],[(1,some ⟨16,[]⟩),(2,some ⟨17,[]⟩)],[],s) := by
  obtain ⟨a,getA,fitA⟩ := word atSite.got model left
  obtain ⟨b,getB,fitB⟩ := word atSite.put model right
  have ok := EchoShared.locked atSite.shared atSite.exactSite pos getA getB
    (Bool.and_eq_true_iff.mpr ⟨fitA,fitB⟩) j tag
  exact ⟨a,b,ok,EchoLock.borrowed ok⟩

def ready (p : Schema.Program) (f : Func) (s : Store) :=
  typed p (ThreadQuestions.erase p f) s &&
  (ScalarReady.snapshot s).ready ⟨16,[]⟩ && (ScalarReady.snapshot s).ready ⟨17,[]⟩

theorem snapshot (ok : ready p f s = true) :
    Static.Models p (ThreadQuestions.erase p f) (ScalarReady.snapshot s) s ∧
    (ScalarReady.snapshot s).ready ⟨16,[]⟩ = true ∧ (ScalarReady.snapshot s).ready ⟨17,[]⟩ = true := by
  simp only [ready,Bool.and_eq_true] at ok
  exact ⟨ScalarReady.snapshotModels ok.1.1,ok.1.2,ok.2⟩

#print axioms verified
#print axioms Site.active
#print axioms Site.capture
#print axioms snapshot
end Makoto.S1.HostLive.EchoLockStep
