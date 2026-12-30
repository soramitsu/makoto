import HostMixedReaderReturn

/-! Start slot ten under the mixed evaluator. Its first call places the
    port reader over the suspended main frame. The nested prefix ends
    back at main, with the exact host world, tape and first local. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

variable {req : HostBox.Request obs} {t : Store} {i : Nat} {span : Span}
    {rest code : Raw.Block}

def saved (i : Nat) (span : Span) (rest : Raw.Block) : Raw.Config Raw.Window :=
  let parent : Raw.Frame Raw.Window :=
    ⟨10,[.block ⟨⟨launch,i,span⟩ :: rest,1⟩],false,false⟩
  ⟨parent,[],1⟩

def initial (req : HostBox.Request obs) (g : Schema.Func) (b : Raw.Budget) :
    Machine.Memory obs := ⟨Calls.boot g 8 (fresh g) b req.input,req.world,req.tape⟩

def opened (req : HostBox.Request obs) (f g : Schema.Func) (b : Raw.Budget) (t : Store) :
    HostBox.Change obs :=
  {data := pack (Machine.Nest.lift (waiting t) (initial req g b)) req.next
    (HostBox.start req f t).stock}

def resumed (req : HostBox.Request obs) (f : Schema.Func) (t : Store)
    (out : Machine.Nest.AnswerOf Raw.Window obs) :=
  pack (Machine.Nest.resume out (receive t out)) req.next (HostBox.start req f t).stock

theorem begin (ok : plain p = true) (h : Shape p f g t)
    (id : req.fid = 10) (depth : req.budget.depth = b.depth+1) (deep : 2 ≤ b.depth)
    (i : Nat) (span : Span) (rest : Raw.Block) :
    effectAt Raw.machine (engine obs req.oracle) p f (HostBox.start req f t)
      (cursor i span rest).live.stack = .ok (opened req f g b t) ∧
    (engine obs req.oracle).shape p f (opened req f g b t).data = true := by
  have views : (Calls.boot f req.fid t req.budget req.input).live.views = [] := by
    simp only [Calls.boot,Calls.viewsOf,h.parent]
    rfl
  have room : 0 < (Calls.boot f req.fid t req.budget req.input).room := by
    change 0 < req.budget.depth-1
    omega
  have run := invoke h (Calls.boot f req.fid t req.budget req.input) id views
  rw [if_pos room] at run
  have pushed : child g (Calls.boot f req.fid t req.budget req.input) =
      Calls.Nest.join (waiting t) (initial req g b).calls := by
    simp only [child,initial,Calls.boot,depth,Nat.add_sub_cancel,
      Calls.viewsOf,Calls.loansOf,Calls.mutsOf,h.child,h.parent,id]
    rfl
  have skip : Machine.marked p launch = false := by
    simp [Machine.marked,launch,h.callee,h.localFn]
  rw [pushed] at run
  constructor
  · have first : effectAt Raw.machine (Machine.engine obs) p f
        (HostBox.start req f t).host (cursor i span rest).live.stack =
        .ok {data := Machine.Nest.lift (waiting t) (initial req g b)} := by
      change Machine.perform p
        ⟨Calls.boot f req.fid t req.budget req.input,req.world,req.tape⟩ launch = _
      simp only [Machine.perform,skip,Bool.false_eq_true,if_false,run]
      rfl
    exact hostStep ok first req.oracle req.next (HostBox.start req f t).stock
  · have typed : Calls.shape p (initial req g b).calls = true := by
      simp [Calls.shape,Calls.State.acts,initial,Calls.boot,h.callee,h.inner]
    exact Calls.Nest.shaped _ (valid h) typed

theorem called (ok : plain p = true) (h : Shape p f g t)
    (dst : destination f = true) (id : req.fid = 10)
    (depth : req.budget.depth = b.depth+1) (deep : 2 ≤ b.depth)
    (body : g.body = some code)
    (ran : drive Raw.machine (Machine.engine obs) p g b n
      ⟨Raw.start Raw.machine 8 code,[],0⟩ (initial req g b) = .success out)
    (word : IntegerEntry.integer .U16 out.value) (i : Nat) (span : Span) (rest : Raw.Block) :
    Live Raw.machine (engine obs req.oracle) p f (Raw.Nesting.budget (saved i span rest) b)
      (out.choices.length + 1) (cursor i span rest) (HostBox.start req f t)
      (Raw.Nesting.resume (saved i span rest) out.state.ticks) (resumed req f t out) := by
  have delivered := delivery h dst ran word
  have moved := embed ok (valid h) ran delivered f (saved i span rest)
    req.oracle req.next (HostBox.start req f t).stock
  obtain ⟨first,shape⟩ := begin ok h id depth deep i span rest
  have paid : 0 < (Raw.Nesting.budget (saved i span rest) b).steps := by
    change 0 < 1 + b.steps
    omega
  have nested : 1 < (Raw.Nesting.budget (saved i span rest) b).depth := by
    change 1 < b.depth+1
    omega
  have initialStep := step (i := i) (span := span) (rest := rest) h body paid nested
  refine Live.more ⟨first,shape,?_,rfl⟩ ?_
  · change (Raw.step Raw.machine p _ {} _).status = _
    rw [initialStep]
  · change Live _ _ _ _ _ _ (Raw.step Raw.machine p _ {} _).state _ _ _
    rw [initialStep]
    exact moved

#print axioms begin
#print axioms called
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
