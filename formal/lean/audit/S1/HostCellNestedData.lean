import HostCellCompleteReport
import HostFlowBytes

/-! Put an ordinary host-calling leaf above suspended callers.
    Every admitted reply is fetched from the original tape. Only
    return can expose the caller or change the loan destination. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Parser (Cursor Frame)
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

structure Stack where
  caller : Parser.Frame
  below : List Parser.Frame
  parent : Calls.Act
  saved : List Calls.Act
  back : Calls.Targets
  dst : Option Nat
  room : Nat
  offset : Nat

def memory (x : Stack) (m : Mem) : Mem :=
  {m with calls := ⟨{m.calls.live with back := x.back, dst := x.dst},
    m.calls.input,x.parent::x.saved,x.room⟩}

def embed (x : Stack) (c : Cursor) : Cursor :=
  Parser.Offset.embed x.offset (x.caller::x.below) c

abbrev Change := HostLive.Machine.Change emptyObs

def adjusted (p : Schema.Program) (x : Stack) (d : Change) : X Change :=
  match d.result with
  | none => .ok ⟨memory x d.data,d.advice,none⟩
  | some v => HostLive.Machine.ordinary (memory x d.data)
      (Calls.answer p (memory x d.data).calls d.data.calls.live.store v)

variable {p : Schema.Program} {x : Stack} {m : Mem} {k : StmtKind}
  {d : Change} {g f : Func} {b : Raw.Budget} {base : StaticFlow.Origin} {c : Cursor}

def Flat (p : Schema.Program) (k : StmtKind) : Prop :=
  ∀ dst i args ghosts, k = .Call dst (.Fn i) args ghosts →
    HostLive.Machine.marked p k = true ∨ ∃ out, Calls.printSite p dst i args ghosts = some out

theorem flat {w next : Raw.Window} {tail : Raw.Spine Raw.Window} {stmt : Stmt}
    (inv : Inv (fun _ => false) base p b c m.calls) (top : c.live.stack = .block w :: tail)
    (found : Raw.machine.fetch w = some (stmt,next)) : Flat p stmt.kind := by
  obtain ⟨g,inv⟩ := inv
  obtain ⟨st,_,ok⟩ := inv.checked
  rw [top] at ok
  have view := Raw.machine.current w
  rw [found] at view
  have code : Raw.machine.rest w = stmt :: Raw.machine.rest next := by
    cases h : Raw.machine.rest w <;> simp_all [Raw.uncons]
  have flow : Flows p g (fun _ => false) (stmt :: Raw.machine.rest next) st
      (dest p g (fun _ => false) tail) := by rw [← code]; exact ok
  obtain ⟨_,pass,_⟩ := splitBlock flow
  intro dst i args ghosts kind
  obtain ⟨kind',site,span⟩ := stmt
  dsimp only at kind
  subst kind'
  simp only [StaticFlow.stmt,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    StaticFlow.action] at pass
  obtain ⟨_,_,pass⟩ := pass
  split at pass
  · exact .inl ‹_›
  · split at pass
    · obtain ⟨out,hit,_⟩ := consoleReady ‹_›
      exact .inr ⟨out,hit⟩
    · obtain ⟨_,bad,_⟩ := Option.bind_eq_some_iff.mp pass
      contradiction

def Kept (m : Mem) (d : Change) : Prop :=
  d.data.calls.saved = m.calls.saved ∧ d.data.calls.live.fid = m.calls.live.fid ∧
  d.data.calls.live.views = m.calls.live.views ∧ d.data.calls.input = m.calls.input

def Matched (p : Schema.Program) (x : Stack) (m : Mem) (d : Change) (k : StmtKind) : Prop :=
  Kept m d ∧ HostLive.Machine.perform p (memory x m) k = adjusted p x d ∧
    (∀ v, d.result = some v → (∃ a, k = .Return a) ∧ d.advice = {} ∧
      d.data.world = m.world ∧ d.data.tape = m.tape)

private theorem inside [Meaning]
    (no : ∀ dst i args ghosts, k ≠ .Call dst i args ghosts)
    (next : ∀ a, k ≠ .Return a)
    (ran : HostLive.Machine.perform p m k = .ok d) : Matched p x m d k := by
  have op (z : Calls.State) : Calls.perform p z k = (do
      let g ← must p.fns[z.live.fid]?
      require ((Calls.touched k).all fun l => !z.live.views.contains l)
      let y ← Calls.inside g z.live.store k
      return Calls.lifted z y) := by
    cases k <;> try rfl
    · exact (no _ _ _ _ rfl).elim
    · exact (next _ rfl).elim
  have unmarked : HostLive.Machine.marked p k = false := by
    cases k <;> try rfl
    exact (no _ _ _ _ rfl).elim
  simp only [HostLive.Machine.perform,unmarked,Bool.false_eq_true,if_false] at ran
  cases done : Calls.perform p m.calls k with
  | error => rw [done] at ran; contradiction
  | ok t =>
    rw [done] at ran
    cases ran
    simp only [op,bindOk,mustOk,reqOk,pureOk] at done
    obtain ⟨g,atFn,_,free,y,step,rfl⟩ := done
    have none := Goal.noResult' next step
    refine ⟨⟨rfl,rfl,rfl,rfl⟩,?_,by simp [Calls.lifted,none]⟩
    simp only [HostLive.Machine.perform,unmarked,Bool.false_eq_true,if_false,op,memory,atFn,
      free,step,adjusted,Calls.lifted,none,must,require,bind,Except.bind,pure,Except.pure,if_true]
    rfl

private theorem host (mark : HostLive.Machine.marked p k = true)
    (ran : HostLive.Machine.perform p m k = .ok d) : Matched p x m d k := by
  have same : HostLive.Machine.check p (memory x m).calls k =
      HostLive.Machine.check p m.calls k := rfl
  simp only [HostLive.Machine.perform,mark,if_true] at ran
  split at ran <;> try contradiction
  rename_i get
  split at ran <;> try contradiction
  rename_i got
  cases ran
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,?_,by simp⟩
  simp only [HostLive.Machine.perform,mark,if_true,same,get]
  simp only [memory,got]
  rfl

private theorem output {dst : Option Nat} {i : Nat} {args : List Arg} {ghosts : List Spec}
    {v : Calls.Output} (unmarked : HostLive.Machine.marked p k = false)
    (kind : k = .Call dst (.Fn i) args ghosts)
    (seen : Calls.printSite p dst i args ghosts = some v)
    (ran : HostLive.Machine.perform p m k = .ok d) : Matched p x m d k := by
  subst k
  obtain ⟨g,fn,out⟩ := Option.bind_eq_some_iff.mp seen
  have op := (Calls.outputBody out).2
  simp only [HostLive.Machine.perform,unmarked,Bool.false_eq_true,if_false] at ran
  cases done : Calls.perform p m.calls (.Call dst (.Fn i) args ghosts) with
  | error => rw [done] at ran; contradiction
  | ok t =>
    rw [done] at ran
    cases ran
    simp only [Calls.perform,Calls.reach,bindOk,mustOk,reqOk] at done
    obtain ⟨a,atFn,_,free,g',found,step⟩ := done
    cases Option.some.inj (fn.symm.trans found)
    simp only [op,out,Calls.emit] at step
    split at step <;> try contradiction
    rename_i success
    cases step
    refine ⟨⟨rfl,rfl,rfl,rfl⟩,?_,by simp⟩
    simp only [HostLive.Machine.perform,unmarked,Bool.false_eq_true,if_false,Calls.perform,memory,
      atFn,free,Calls.reach,fn,op,out,Calls.emit,success,must,require,bind,Except.bind,if_true]
    rfl

private theorem returning {arg : Option Schema.Operand} (alone : m.calls.saved = [])
    (ran : HostLive.Machine.perform p m (.Return arg) = .ok d) :
    Matched p x m d (.Return arg) := by
  simp only [HostLive.Machine.perform,HostLive.Machine.marked,Bool.false_eq_true,if_false] at ran
  cases done : Calls.perform p m.calls (.Return arg) with
  | error => rw [done] at ran; contradiction
  | ok t =>
    rw [done] at ran
    cases ran
    simp only [Calls.perform,bindOk,mustOk,reqOk] at done
    obtain ⟨g,atFn,_,free,step⟩ := done
    cases arg with
    | none =>
      simp only [bindOk,pureOk,Calls.answer,alone,Except.ok.injEq] at step
      obtain ⟨_,rfl,rfl⟩ := step
      refine ⟨⟨alone.symm,rfl,rfl,rfl⟩,?_,fun _ _ => ⟨⟨_,rfl⟩,rfl,rfl,rfl⟩⟩
      simp only [HostLive.Machine.perform,HostLive.Machine.marked,Bool.false_eq_true,if_false,
        Calls.perform,memory,atFn,free,must,require,bind,Except.bind,pure,Except.pure,if_true]
      rfl
    | some operand =>
      simp only [bindOk,mustOk,Calls.answer,alone,Except.ok.injEq] at step
      obtain ⟨_,got,rfl⟩ := step
      refine ⟨⟨alone.symm,rfl,rfl,rfl⟩,?_,fun _ _ => ⟨⟨_,rfl⟩,rfl,rfl,rfl⟩⟩
      simp only [HostLive.Machine.perform,HostLive.Machine.marked,Bool.false_eq_true,if_false,
        Calls.perform,memory,atFn,free,got,must,require,bind,Except.bind,if_true]
      rfl

theorem statement [Meaning] (alone : m.calls.saved = []) (localCall : Flat p k)
    (ran : HostLive.Machine.perform p m k = .ok d) : Matched p x m d k := by
  by_cases ret : ∃ a, k = .Return a
  · obtain ⟨_,rfl⟩ := ret; exact returning alone ran
  by_cases mark : HostLive.Machine.marked p k = true
  · exact host mark ran
  by_cases call : ∃ dst i args ghosts, k = .Call dst i args ghosts
  · obtain ⟨dst,⟨i⟩,args,ghosts,eq⟩ := call
    obtain ⟨_,out⟩ := (localCall _ _ _ _ eq).resolve_left mark
    exact output (Bool.eq_false_iff.mpr mark) eq out ran
  exact inside (fun _ _ _ _ eq => call ⟨_,_,_,_,eq⟩) (fun _ eq => ret ⟨_,eq⟩) ran

theorem effect [Meaning] (inv : Inv (fun _ => false) base p b c m.calls)
    (alone : m.calls.saved = [])
    (ran : effectAt Raw.machine (HostLive.Machine.engine emptyObs) p f m c.live.stack = .ok d) :
    Kept m d ∧ effectAt Raw.machine (HostLive.Machine.engine emptyObs) p f
        (memory x m) c.live.stack = adjusted p x d ∧
      (∀ v, d.result = some v → (∃ w next tail s a, c.live.stack = .block w :: tail ∧
        Raw.machine.fetch w = some (s,next) ∧ s.kind = .Return a) ∧
        d.advice = {} ∧ d.data.world = m.world ∧ d.data.tape = m.tape) := by
  cases top : c.live.stack with
  | nil => rw [top] at ran; contradiction
  | cons head tail =>
    rw [top] at ran
    cases head with
    | block w =>
      simp only [effectAt] at ran ⊢
      cases found : Raw.machine.fetch w with
      | none =>
        rw [found] at ran
        cases ran; exact ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,by simp⟩
      | some pair =>
        obtain ⟨s,next⟩ := pair
        rw [found] at ran
        obtain ⟨same,eff,endAt⟩ := statement (x := x) alone (flat inv top found) ran
        refine ⟨same,eff,fun v ret => ?_⟩
        obtain ⟨⟨a,kind⟩,more⟩ := endAt v ret
        exact ⟨⟨w,next,tail,s,a,rfl,found,kind⟩,more⟩
    | loop l phase =>
      cases phase
      · cases ran; exact ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,by simp⟩
      · simp only [effectAt,HostLive.Machine.engine] at ran ⊢
        cases done : Calls.branch m.calls l.cond with
        | error => rw [done] at ran; contradiction
        | ok t =>
          rw [done] at ran; cases ran
          simp only [Calls.branch,bindOk,pureOk,reqOk] at done
          obtain ⟨_,free,y,step,rfl⟩ := done
          have none := Goal.noResult (f := f) (i := .If l.cond [] []) (by simp) step
          refine ⟨⟨rfl,rfl,rfl,rfl⟩,?_,by simp [none]⟩
          simp only [Calls.branch,memory,free,step,adjusted,none,require,bind,Except.bind,
            pure,Except.pure,if_true]
          rfl
      · cases ran; exact ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,by simp⟩

#print axioms flat
#print axioms statement
#print axioms effect

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested
