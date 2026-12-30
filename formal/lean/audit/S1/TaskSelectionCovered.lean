import TaskSelectionTotal
import TaskSelectionMinimum

/-! Preserve the executable worker test at every suspended instruction.
    Replies may range over the entire host choice type. -/
namespace Makoto.S1.HostReserve.VC.Scheduled.Fork.Budgeted
open Schema Raw.Full HostLive HostBox
open Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {obs : Obs} {bytes : List UInt8} {b : Raw.Budget}
    {fuel i n : Nat} {plan : TaskProgram.Plan}

variable {fallback : Nat} {test : Nat → Bool}

variable {a : Input} {q : Pc} {f : Func} {c : Control} {s : State}
    {testC : VC.Test Raw.Window} {d : X Change}

def Covered (p : Schema.Program) (obs : Obs) : Frame Pc → Prop
  | .active _ f b n c s => ∃ t, VC.check Raw.machine p f obs b false t n c s = true
  | _ => True

theorem started (ok : program p a obs false (accepted test) = true) :
    Covered p obs (Scheduled.start p q a) := by
  simp only [program,Bool.and_eq_true,decide_eq_true_eq] at ok
  have run := ok.2
  split at run <;> try contradiction
  rename_i f z idx first
  split at run <;> try contradiction
  rename_i store prepared
  simp only [Scheduled.start,if_neg (Nat.ne_of_gt ok.1),Machine.VC.initial,idx,first,prepared,
    Option.bind_eq_bind,Option.bind_some]
  exact ⟨_,run⟩

theorem updated (ok : VC.next Raw.machine p b false testC
    (VC.check Raw.machine p f obs b false testC n) c d = true) :
    Covered p obs (update p q f b n c d) := by
  cases d with
  | error => simp [VC.next] at ok
  | ok v =>
    simp only [VC.next,Bool.and_eq_true] at ok
    simp only [update,ok.1,if_true]
    cases st : (Raw.step Raw.machine p b v.advice c).status <;> cases ret : v.result <;>
      simp only [st,ret,Bool.and_eq_true] at ok <;>
      first | exact ⟨testC,ok.2⟩ | trivial | simp [ok.2.1,Covered]

theorem permitted (ok : VC.check Raw.machine p f obs b false testC (n+1) c s = true) :
    spent Raw.machine b c = false ∧ atTop Raw.machine (Machine.marked p) c.live.stack = false ∧
    ∀ bit (x : Machine.Choice obs),
      Covered p obs (Explore.resumeAt p q f b n c s bit x) := by
  simp only [VC.check] at ok
  split at ok <;> try contradiction
  rename_i room
  split at ok <;> try contradiction
  rename_i clear
  have quiet := Bool.eq_false_iff.mpr clear
  refine ⟨Bool.eq_false_iff.mpr room,quiet,?_⟩
  intro bit x
  unfold Explore.resumeAt
  rw [quietStep (y := VC.fallback obs) quiet]
  apply updated (testC := testC)
  cases tag : atTop Raw.machine (heap p) c.live.stack <;> cases bit <;>
    simp only [tag,Bool.and_eq_true,Bool.not_true,Bool.not_false,Bool.false_or,Bool.true_or,
      Bool.true_and,Bool.false_and,and_true] at ok ⊢ <;> first | exact ok | exact ok.1 | exact ok.2

#print axioms started
#print axioms updated
#print axioms permitted
end Makoto.S1.HostReserve.VC.Scheduled.Fork.Budgeted
