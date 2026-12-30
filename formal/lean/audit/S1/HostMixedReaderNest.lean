import HostMixedReplayCover
import HostParentRun
import HostReturnSlots

/-! Embed an actual successful standalone environment reader as
    a prefix of the mixed machine. Echo lacks the two intrinsics
    that could change the fresh-name stock during this prefix. -/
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

def allowed (f : Schema.Func) : Bool :=
  match f.intrinsic with
  | some (.Heap .BoxTryNew) | some (.Heap .VecTryReserve) => false
  | _ => true

def plain (p : Schema.Program) := p.fns.all allowed

theorem unmarked (ok : plain p = true) (stmt : StmtKind) :
    HostReserve.marked p stmt = false ∧ HostBox.marked p stmt = false := by
  cases stmt <;> try exact ⟨rfl,rfl⟩
  rename_i dst call args ghosts
  cases call <;> try exact ⟨rfl,rfl⟩
  rename_i i
  cases slot : p.fns[i]? with
  | none => simp [HostReserve.marked,HostBox.marked,slot]
  | some fn =>
    have test := List.all_eq_true.mp ok fn (List.mem_of_getElem? slot)
    simp only [HostReserve.marked,HostBox.marked,slot,Option.bind_some]
    unfold allowed at test
    split at test <;> try contradiction
    constructor <;> split <;> first | rfl | contradiction

def pack (s : Machine.Memory obs) (i : Nat) (stock : List Nat) : HostBox.Memory obs :=
  ⟨s,i,stock⟩

def reply (d : Machine.Change obs) (i : Nat) (stock : List Nat) : HostBox.Change obs :=
  ⟨pack d.data i stock,d.advice,d.result⟩

theorem hostStep {stack : Raw.Spine Raw.Window} (ok : plain p = true)
    (ran : effectAt Raw.machine (Machine.engine obs) p f s stack = .ok d)
    (o : Heap.Oracle) (i : Nat) (stock : List Nat) :
    effectAt Raw.machine (engine obs o) p f (pack s i stock) stack = .ok (reply d i stock) := by
  cases stack with
  | nil => contradiction
  | cons a tail =>
    cases a with
    | block w =>
      simp only [effectAt] at ran ⊢
      cases got : Raw.machine.fetch w with
      | none => rw [got] at ran; cases ran; rfl
      | some pair =>
        obtain ⟨stmt,x⟩ := pair
        rw [got] at ran
        change Machine.perform p s stmt.kind = .ok d at ran
        have skip := unmarked ok stmt.kind
        simp only [engine,HostReserve.engine,HostReserve.perform,skip.1,Bool.false_eq_true,
          if_false,HostBox.perform,skip.2,pack,ran]
        rfl
    | loop l phase first =>
      cases phase with
      | head =>
        change Machine.ordinary s (Calls.branch s.calls l.cond) = .ok d at ran
        change HostBox.ordinary (pack s i stock)
          (Machine.ordinary s (Calls.branch s.calls l.cond)) = _
        rw [ran]
        rfl
      | top | body => cases ran; rfl

theorem embed (ok : plain p = true) (valid : Calls.Nest.Valid p up)
    (ran : drive Raw.machine (Machine.engine obs) p g b n c s = .success out)
    (delivered : Machine.Nest.delivery p up out m)
    (parent : Schema.Func) (before : Raw.Config Raw.Window)
    (o : Heap.Oracle) (i : Nat) (stock : List Nat) :
    Live Raw.machine (engine obs o) p parent (Raw.Nesting.budget before b) out.choices.length
      (Raw.Nesting.lift false before c) (pack (Machine.Nest.lift up s) i stock)
      (Raw.Nesting.resume before out.state.ticks) (pack (Machine.Nest.resume out m) i stock) := by
  induction n generalizing c s out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ran
    dsimp only at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    rename_i d did
    split at ran <;> try contradiction
    rename_i shape
    have eff := Machine.Nest.effect (g := parent) up did
    split at ran <;> try contradiction
    · rename_i status result
      cases next : drive Raw.machine (Machine.engine obs) p g b n
          (Raw.step Raw.machine p b d.advice c).state d.data with
      | rejected => rw [next] at ran; contradiction
      | success q =>
        rw [next] at ran
        cases ran
        simp only [Machine.Nest.mapped,result] at eff
        have actual := hostStep ok eff o i stock
        have typed := Calls.Nest.shaped up valid shape
        refine Live.more (d := reply (Machine.Nest.extended up d) i stock)
          ⟨actual,typed,?_,result⟩ ?_
        · simp only [reply,Machine.Nest.extended,Raw.Nesting.step,Raw.Nesting.event,status]
        simpa only [reply,Machine.Nest.extended,Raw.Nesting.step,Raw.Nesting.event,status,
          Machine.Nest.resume] using ih next delivered
    · rename_i value status result
      split at ran <;> try contradiction
      cases ran
      have plainAdvice := Machine.Nest.advice did result
      rw [plainAdvice] at status
      obtain ⟨give,fit⟩ := delivered
      have sent : Calls.answer p (Calls.Nest.join up d.data.calls) d.data.calls.live.store value =
          .ok {data := m} := give
      simp only [Machine.Nest.mapped,result,sent,Machine.ordinary] at eff
      have actual := hostStep ok eff o i stock
      refine Live.more ⟨actual,fit,?_,rfl⟩ ?_
      · simp only [reply,Raw.Nesting.step,Raw.Nesting.event,status,Bool.false_eq_true,ite_false]
      simp only [reply,Raw.Nesting.step,Raw.Nesting.event,status,plainAdvice,Machine.Nest.resume]
      exact .here _ _

#print axioms unmarked
#print axioms hostStep
#print axioms embed
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
