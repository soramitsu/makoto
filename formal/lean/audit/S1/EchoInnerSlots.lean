import EchoInnerCheck
import HostTicketTypes
import HostWriteSet

/-! A local trace with no writes to either host destination preserves
    the worker's ability to receive or close, including outstanding
    range checks accumulated on earlier iterations. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Inner
open Schema Raw Full Goal EchoFrameCall
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f frame sender shift : Func} {m : Calls.State}
  {a : Spans} {j l : Schema.Span} {s t mid : Store} {obs : Machine.Obs} {w z : IOState obs}
  {xs ys : List Int} {fd : Int} {acc k u sent fuel : Nat}
  {b : Budget} {base : Meaning} {out : EchoBuffer.Result (IOState obs)}
  {x y : Machine.Memory obs} {op : StmtKind} {act : Advice}

structure Preserves (f : Func) (s t : Store) : Prop where
  width : t.locals.length = s.locals.length
  receive : t.locals[11]? = s.locals[11]?
  close : t.locals[33]? = s.locals[33]?
  typed : TicketTypes f s → TicketTypes f t

theorem Preserves.trans (left : Preserves f s t) (right : Preserves f t mid) : Preserves f s mid :=
  ⟨right.width.trans left.width,right.receive.trans left.receive,right.close.trans left.close,
    fun h => right.typed (left.typed h)⟩

theorem Preserves.refl (f : Func) (s : Store) : Preserves f s s := ⟨rfl,rfl,rfl,id⟩

theorem Preserves.put (h : Preserves f s t) (i : Nat) (v : Full.Value)
    (left : i ≠ 11) (right : i ≠ 33) : Preserves f s (EchoReceive.put t i v) :=
  ⟨by simpa [EchoReceive.put] using h.width,
    (EchoReceive.putOther left).trans h.receive,(EchoReceive.putOther right).trans h.close,
    fun old d mem => h.typed old d (List.mem_filter.mp mem).1⟩

def plain : StmtKind → Bool
  | .Let .. | .Assign .. | .If .. | .Break .. => true
  | _ => false

def localOnly (k : StmtKind) : Bool :=
  plain k && !((Calls.touched k).contains 11) && !((Calls.touched k).contains 33)

theorem inside {d : Full.Change} (regular : plain op = true)
    (run : Calls.inside f s op = .ok d) (ok : TicketTypes f s) :
    TicketTypes f d.data := by
  cases op <;> try contradiction
  case Assign =>
    simp only [Calls.inside,Calls.write,bindOk,reqOk,mustOk,pureOk] at run
    obtain ⟨_,_,⟨_,_⟩,one,_,store,rfl⟩ := run
    exact (ok.read one).assigned store
  all_goals simp only [Calls.inside] at run; exact ok.perform (by trivial) run

theorem localStep {d : Calls.Change} (fn : p.fns[m.live.fid]? = some f) (safe : localOnly op = true)
    (run : Calls.perform p m op = .ok d) :
    p.fns[d.data.live.fid]? = some f ∧ Preserves f m.live.store d.data.live.store := by
  simp [localOnly] at safe
  have regular := safe.1.1
  rw [Calls.perform,bindOk] at run
  obtain ⟨g,decl,go⟩ := run
  rw [mustOk,fn] at decl
  cases decl
  rw [bindOk] at go
  obtain ⟨_,_,go⟩ := go
  cases op <;> try contradiction
  all_goals
    simp only [bindOk,pureOk] at go
    obtain ⟨out,ran,rfl⟩ := go
    have a := Calls.insideSame safe.1.2 ran
    exact ⟨fn,a.1,a.2,(Calls.insideSame safe.2 ran).2,inside safe.1.1 ran⟩

theorem preserveStep (fn : p.fns[x.calls.live.fid]? = some f) (safe : localOnly op = true)
    (run : Machine.perform p x op = .ok ⟨y,act,none⟩) :
    p.fns[y.calls.live.fid]? = some f ∧ Preserves f x.calls.live.store y.calls.live.store := by
  have regular := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp safe).1).1
  have unmarked : Machine.marked p op = false := by cases op <;> first | rfl | contradiction
  simp only [Machine.perform,unmarked,Bool.false_eq_true,if_false] at run
  cases call : Calls.perform p x.calls op with
  | error => rw [call] at run; contradiction
  | ok d =>
    rw [call,Machine.ordinary] at run
    have e := congrArg (fun q : Machine.Change obs => q.data.calls) (Except.ok.inj run)
    change d.data = y.calls at e
    rw [← e]
    exact localStep fn safe call

theorem preservePath {ops : List (Nat × StmtKind × Advice)}
    (fn : p.fns[x.calls.live.fid]? = some f)
    (safe : ops.all (fun k => localOnly k.2.1) = true) (run : EchoReceive.Trace p ops x y) :
    Preserves f x.calls.live.store y.calls.live.store := by
  induction run with
  | done => exact .refl ..
  | step first _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at safe
    obtain ⟨decl,h⟩ := preserveStep fn safe.1 first
    exact h.trans (ih decl safe.2)

#print axioms preservePath
end Makoto.S1.HostLive.StaticFlow.Worker.Inner
