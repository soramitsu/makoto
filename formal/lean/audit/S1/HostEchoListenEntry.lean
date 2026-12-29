import HostEchoListenDrive

/-! A complete nonallocating entry can carry its actual return
    contract to every matching tape. Keep the selected depth, argument
    list, incoming world and call input fixed. Both resource allowances
    and the allocation cursor can vary independently. -/
namespace Makoto.S1.HostReserve.VC.Package.Echo.Parent.Listen
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {cap : Raw.Budget} {n : Nat}
    {c : Ctrl} {s : Memory} {r : Trace} {xs : Log} {d : Change} {stack : Stack}
    {bs : List UInt8} {seed : HostBox.Request emptyObs} {t : Store}

private theorem actualEffect (plain : StaticFlow.CellStep.Mutex.independent p stack = true)
    (ran : effectAt Raw.machine driver p f s stack = .ok d)
    (tail : Matches xs d.data.host.tape) :
    Matches (record p s xs stack) s.host.tape := by
  cases stack with
  | nil => contradiction
  | cons h rest =>
    cases h with
    | block w =>
      cases found : Raw.machine.fetch w with
      | none =>
        simp only [effectAt,record,found] at ran ⊢
        cases ran
        exact tail
      | some pair =>
        obtain ⟨stmt,u⟩ := pair
        simp only [StaticFlow.CellStep.Mutex.independent,found,Bool.and_eq_true,Bool.not_eq_true'] at plain
        simp only [effectAt,record,found,driver,HostReserve.engine,HostReserve.perform,
          plain.1,Bool.false_eq_true,if_false,HostBox.perform,plain.2,Machine.perform,observed] at ran ⊢
        split at ran
        · rename_i yes
          split at ran <;> try contradiction
          rename_i check
          split at ran <;> cases ran
          simp only [yes,if_true,check,Matches]
          exact ⟨trivial,tail⟩
        · rename_i no
          rw [if_neg no]
          unfold Machine.ordinary at ran
          split at ran <;> cases ran
          exact tail
    | loop l phase first =>
      cases phase with
      | head =>
        simp only [effectAt,driver,HostReserve.engine,HostBox.engine,Machine.engine,Machine.ordinary] at ran
        split at ran <;> cases ran
        exact tail
      | body | top => cases ran; exact tail

theorem actualTrace (ok : walk p f cap n c s = some r) : Matches r.log s.host.tape := by
  induction n generalizing c s r with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Bool.and_eq_true] at ok
    obtain ⟨_,⟨plain,_⟩,ok⟩ := ok
    split at ok <;> try contradiction
    rename_i d did
    simp only [Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,ok⟩ := ok
    split at ok <;> try contradiction
    · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨r,later,rfl⟩ := ok
      exact actualEffect plain did (ih later)
    · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨_,_,rfl⟩ := ok
      exact actualEffect (xs := []) plain did trivial

structure Entry (bs : List UInt8) (p : Schema.Program) (f : Func)
    (c : Ctrl) (t : Store) (seed : HostBox.Request emptyObs) (r : Trace) : Prop where
  decoded : Raw.decodeAll bs = some p
  fn : p.fns[seed.fid]? = some f
  start : Raw.beginAt Raw.machine p seed.fid = some c
  ready : Calls.prepare p f seed.args = some t
  depth : 0 < seed.budget.depth
  walked : ∃ n, walk p f {seed.budget with steps := r.state.ticks} n c
    (HostBox.start seed f t) = some r

theorem Entry.actual (h : Entry bs p f c t seed r) : Matches r.log seed.tape := by
  obtain ⟨_,ran⟩ := h.walked
  exact actualTrace ran

def resize (seed : HostBox.Request emptyObs) (steps fuel i : Nat) (o : Heap.Oracle) (rs : Tape) :=
  {seed with budget := {seed.budget with steps},fuel,next := i,oracle := o,tape := rs}

def Accepted [Goal.Meaning] (p : Schema.Program) (f : Func) (c : Ctrl) (t : Store)
    (r : Trace) (a : HostBox.Request emptyObs) (response : HostBox.Result emptyObs) :=
  MatchesRun a.budget a.fuel a.next (HostBox.start a f t).stock r response ∧
  ∀ out, response = .success out →
    Raw.Full.Correct Raw.machine (HostReserve.engine emptyObs a.oracle) p f
      a.budget c (HostBox.start a f t) out ∧
    Raw.run Raw.source p a.budget (Raw.erase Raw.machine c) out.choices =
      (.returned,Raw.erase Raw.machine out.state) ∧
    Goal.Promises p f a.args out.memory.host.calls.live.store out.value

theorem Entry.contract [Goal.Meaning] (h : Entry bs p f c t seed r)
    (post : Goal.Promises p f seed.args r.calls.live.store r.value)
    (steps fuel i : Nat) (o : Heap.Oracle) (rs : Tape) (same : Matches r.log rs) :
    let a := resize seed steps fuel i o rs
    Accepted p f c t r a (HostReserve.enter p a) := by
  intro a
  obtain ⟨read,idx,start,ready,depth,n,ran⟩ := h
  have zero : c.ticks = 0 := by
    simp only [Raw.beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at start
    obtain ⟨_,_,_,_,rfl⟩ := start
    rfl
  have replay : MatchesRun a.budget a.fuel a.next (HostBox.start a f t).stock r
      (HostReserve.enter p a) := by
    have ok := simulate (m := a.fuel) (i := a.next) (stock := (HostBox.start a f t).stock)
      (b := a.budget) ran rfl rs same o rfl (by rw [zero]; exact Nat.zero_le _)
    simp only [HostReserve.enter,a,resize,Nat.ne_of_gt depth,if_false,idx,start,ready]
    exact ok
  refine ⟨replay,fun out result => ?_⟩
  rw [result] at replay
  obtain ⟨_,_,value,_,_,_,calls,_⟩ := replay
  have entered : HostReserve.entry bs a = .success out := by simp only [HostReserve.entry,read,result]
  obtain ⟨p',f',c',t',decoded,fn,first,prepared,correct,_⟩ := HostReserve.fromBytes entered
  cases Option.some.inj (read.symm.trans decoded)
  cases Option.some.inj (idx.symm.trans fn)
  cases Option.some.inj (start.symm.trans first)
  cases Option.some.inj (ready.symm.trans prepared)
  refine ⟨correct,?_,?_⟩
  · rw [← Raw.projects,Raw.finalView,correct.2.1]
  · rw [calls,value]
    exact post

def inspectEntry (p : Schema.Program) (seed : HostBox.Request emptyObs) : Option Trace := do
  guard (0 < seed.budget.depth)
  let f ← p.fns[seed.fid]?
  let c ← Raw.beginAt Raw.machine p seed.fid
  let t ← Calls.prepare p f seed.args
  let r ← walk p f seed.budget seed.fuel c (HostBox.start seed f t)
  guard (r.state.ticks == seed.budget.steps)
  return r

theorem entryValid (read : Raw.decodeAll bs = some p) (ok : inspectEntry p seed = some r) :
    ∃ f c t, Entry bs p f c t seed r := by
  simp only [inspectEntry,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,beq_iff_eq] at ok
  obtain ⟨_,depth,f,fn,c,start,t,ready,r,ran,_,time,rfl⟩ := ok
  refine ⟨f,c,t,read,fn,start,ready,depth,seed.fuel,?_⟩
  rw [time]
  exact ran

#print axioms entryValid
#print axioms actualTrace
#print axioms Entry.actual
#print axioms Entry.contract
end Makoto.S1.HostReserve.VC.Package.Echo.Parent.Listen
