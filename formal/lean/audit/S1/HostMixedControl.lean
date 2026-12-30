import HostMixedDepth

/-! The control cursor and host stack agree at the first call.
    Establish the exact continuation, including both interpreter clocks. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192


namespace Startup
variable {p : Schema.Program} {f g : Func} {t : Store} {obs : Machine.Obs}

variable {b : Raw.Budget} {i : Nat} {span : Span} {rest code : Raw.Block}

def inside (i : Nat) (span : Span) (rest code : Raw.Block) : Raw.Config Raw.Window :=
  let saved : Raw.Frame Raw.Window :=
    ⟨10,[.block ⟨⟨launch,i,span⟩ :: rest,1⟩],false,false⟩
  ⟨Raw.start Raw.machine 8 code,[saved],1⟩

theorem step (h : Shape p f g t) (body : g.body = some code)
    (steps : 0 < b.steps) (depth : 1 < b.depth) :
    Raw.step Raw.machine p b {} (cursor i span rest) =
      ⟨.call,.running,inside i span rest code⟩ := by
  have move : ¬ (0 + 1 > b.steps) := by omega
  have descend : ¬ (0 + 1 ≥ b.depth) := by omega
  have get : Raw.machine.fetch (Raw.machine.start (⟨launch,i,span⟩ :: rest)) =
      some (⟨launch,i,span⟩,⟨⟨launch,i,span⟩ :: rest,1⟩) := rfl
  simp only [Raw.step,cursor,Raw.start,Raw.dispatch,get]
  simp only [Raw.fetch,launch,Raw.locking,
    Bool.false_and,Bool.false_eq_true,ite_false,move,Raw.plan,Raw.invoke,h.callee,
    body,Raw.act,List.length_nil,descend]
  rfl

variable {a : HostReserve.VC.Input} {Q : Rules.Goal} {J : Rules.Continue} {n : Nat}

theorem advance (h : Shape p f g t) (body : g.body = some code)
    (id : a.fid = 10) (steps : 0 < a.budget.steps) (depth : 1 < a.budget.depth) :
    Rules.generate p f obs a.budget true Q J (n+1) (cursor i span rest) (boot a f t) ↔
    Rules.generate p f obs a.budget true Q J n (inside i span rest code)
      (entered g (boot a f t)) := by
  let s := boot a f t
  have clear : s.calls.live.views = [] := by
    simp only [s,boot,Calls.boot,Calls.viewsOf,h.parent]
    rfl
  have room : 0 < (boot a f t).calls.room := Nat.sub_pos_of_lt depth
  have run : spent Raw.machine a.budget (cursor i span rest) = false := by
    change (true && decide (a.budget.steps ≤ 0)) = false
    simp [Nat.not_le.mpr steps]
  have law := step (i := i) (span := span) (rest := rest) h body steps depth
  rw [Rules.generate]
  simp only [run,Bool.false_eq_true,ite_false,effect (obs := obs) h (boot a f t) id clear i span rest,room,ite_true,Rules.next,
    HostReserve.VC.follow,typedCall h a id,law,true_and]
  exact ⟨fun all => all false (HostReserve.VC.fallback obs),fun good _ _ => good⟩

#print axioms step
#print axioms advance
end Startup
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
