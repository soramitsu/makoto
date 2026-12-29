import HostCellJoinedJobs

/-! Execute the live ordinary prefix and switch at its actual
    Sync.MutexNew call. A failed ordinary step at any other location
    cannot establish the handoff. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision Race
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

open Nested.After.Minimum

variable {p : Schema.Program} {o : Heap.Oracle} {f : Func} {tape : Race.Tape}
    {s : Chain} {q : Start} {n : Nat} {bs : List UInt8}
    {c : Ctrl} {m : World}

theorem switch (ok : Mutex.Stop p o f n c m q) :
    q.ctrl.ticks = 28 ∧ next p f o q.ctrl q.data = .jobs (.running (Mutex.initial q)) := by
  have h := ok.site
  simp only [atMutex,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨h.1.1.2,?_⟩
  simp only [next,ok.room,Bool.false_eq_true,ite_false,ok.fault,ok.site,ite_true]
  have old : (⟨q.ctrl,q.data,fun _ => none⟩ : Start) = q := by rw [← ok.blank]
  rw [old]

theorem compose (ok : Mutex.Stop p o f 64 c m q)
    (endAt : Finishes (Step p f o tape) (.jobs (Decision.verdict o)) (turns o)
      (.jobs (.running (Mutex.initial q)))) :
    Finishes (Step p f o tape) (.jobs (Decision.verdict o)) (64 + turns o) (.core c m) := by
  obtain ⟨k,lt,path⟩ := ok.trace
  obtain ⟨ticks,step⟩ := switch ok
  have early : q.ctrl.ticks < root.budget.steps := by rw [ticks]; decide
  have hand := advance (c := q.ctrl) (s := q.data) (p := p) (f := f) (o := o)
    (tape := tape) (result := .jobs (Decision.verdict o)) (n := turns o) (by rw [step]; exact endAt)
  exact Joined.relax ((ordinary path early tape).2.2 _ _ hand) (by omega)

theorem reached (inspected : Decision.inspect bs = some (p,s)) : Mutex.Reached p s.first.before := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨_,_,_,_,_,_,_,checked,_⟩ := Decision.inspectSound inspected
  obtain ⟨_,input⟩ := checked.inspect
  obtain ⟨_,_,fn⟩ := checked.launchFn
  have joined := (Accept.scheduled (o := grant) input fn rfl rfl).approach.joined
  exact Mutex.actual (Mutex.joined joined).first.read

def entry (f : Func) (c : Ctrl) (t : Store) : Phase :=
  .core c (HostBox.start HostReserve.VC.Package.Echo.Parent.request f t)

theorem fromBytes (inspected : Decision.inspect bs = some (p,s))
    (ok : Prefix.verified p = true) :
    (∀ z, Raw.Represents bs z ↔ z = p) ∧
    ∃ f c t, p.fns[10]? = some f ∧ Raw.beginAt Raw.machine p 10 = some c ∧
      Calls.prepare p f [] = some t ∧
      ∀ o tape, Finishes (Step p f o tape) (.jobs (Decision.verdict o)) (64 + turns o) (entry f c t) := by
  obtain ⟨f,c,t,slot,first,frame,run⟩ := (reached inspected).state
  exact ⟨(Decision.inspectSound inspected).1,f,c,t,slot,first,frame,
    fun o tape => compose (run o) (scheduled inspected ok)⟩

#print axioms compose
#print axioms fromBytes

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Joined
