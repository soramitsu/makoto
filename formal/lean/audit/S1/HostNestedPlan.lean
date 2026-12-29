import HostNestedLocal
import HostNestedConsole
import HostNestedValue
import HostNullaryReturn
import HostValueChecks

/-! A host function called from another host activation. Its caller
    keeps the entire saved stack and receives the world at return.
    An explicit policy chooses the admissible call edges. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Nested
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

structure Suspended where
  caller : Raw.Frame Window
  saved : List (Raw.Frame Window)
  up : Calls.Act
  outer : List Calls.Act
  dst : Nat
  input : Calls.Oracle
  depth : Nat
  deadline : Nat

def Suspended.atPC (t : Suspended) := pos (t.caller::t.saved)
def Suspended.data (t : Suspended) := active (t.up::t.outer) (some t.dst) t.depth t.input

def plan (p : Schema.Program) (allow : Policy) : Block → Bool
  | [] => true
  | [⟨.Return _,_,_⟩] => true
  | ⟨.If c yes no,_,_⟩::rest =>
    stays c && plan p allow yes && plan p allow no && plan p allow rest
  | ⟨.Call (some d) (.Fn k) xs [],_,_⟩::rest =>
    (Machine.marked p (.Call (some d) (.Fn k) xs []) || allow k xs) && plan p allow rest
  | ⟨.Call none (.Fn k) xs [],_,_⟩::rest => consoleSite p k xs && plan p allow rest
  | ⟨k,_,_⟩::rest => localOp k && plan p allow rest

def stack (p : Schema.Program) (allow : Policy) : Raw.Spine Window → Prop
  | [] => True
  | .block y :: more => plan p allow (machine.rest y) = true ∧ stack p allow more
  | _ => False

def Returns [Meaning] (p : Schema.Program) (f : Func) (t : Suspended) (I : Continue Window) :=
  ∀ v r u, Static.Has p false f.ret v → Goal.Promises p f [] r v →
    Goal.Delivered [] t.up.store r (some t.dst) v u →
    Calls.shape p ⟨{t.up with store := u},t.input,t.outer,t.depth+1⟩ = true →
    ∀ w n, n ≤ t.deadline →
      I ⟨t.caller,t.saved,n⟩ ⟨{t.up with store := u},t.input,t.outer,t.depth+1⟩ w

def Running [Meaning] (p : Schema.Program) (f : Func) (i : Nat) (allow : Policy) (N H : Nat) (I : Continue Window) :
    Continue Window :=
  fun c m _ =>
    ∃ t : Suspended, t.deadline ≤ H ∧ Returns p f t I ∧
    ∃ x n spine s h, c = t.atPC i x n spine ∧ m = t.data i s ∧
      room N t.deadline n h ∧ Timing 0 h n (machine.rest x) spine ∧
      plan p allow (machine.rest x) = true ∧ stack p allow spine ∧
      Wrapper.Pending p f [] (machine.rest x) s (Resumes p f [] spine)

def inside [Meaning] (p : Schema.Program) (f : Func) (i : Nat) (allow : Policy) (N H : Nat) (I : Continue Window) :
    Continue Window :=
  fun c m w => I c m w ∨ Running p f i allow N H I c m w

def layers [Meaning] (p : Schema.Program) (f : Func) (i : Nat) (allow : Policy) (N H : Nat) (I : Continue Window) :=
  timedExtend p (inside p f i allow N H I) H

variable [Meaning] {p : Schema.Program} {f g entry : Func} {x : Window}
  {i h n H N site : Nat} {allow : Policy} {b : Raw.Budget} {Q : Machine.Goal Window}
  {slots : List Nat} {root : Origin} {obs : Machine.Obs} {sp : Schema.Span}
  {w : Effects.World} {t : Suspended} {I : Continue Window}
  {s : Store} {spine : Raw.Spine Window} {code : Block}

theorem Running.time {c : Raw.Config Window} {m : Calls.State}
    (run : Running p f i allow N H I c m w) : c.ticks < H := by
  obtain ⟨t,deadline,_,x,k,spine,s,h,rfl,_,allowed,length,_,_,left⟩ := run
  have early := smaller left length
  change k < H
  unfold room at allowed
  omega

theorem resume (deadline : t.deadline ≤ H) (returnTo : Returns p f t I)
    (allowed : room N t.deadline n h) (length : Timing 0 h n (machine.rest x) spine)
    (test : plan p allow (machine.rest x) = true) (stacked : stack p allow spine)
    (left : Wrapper.Pending p f [] (machine.rest x) s (Resumes p f [] spine)) :
    inside p f i allow N H I (t.atPC i x n spine) (t.data i s) w :=
  .inr ⟨t,deadline,returnTo,x,n,spine,s,h,rfl,rfl,allowed,length,test,stacked,left⟩

theorem host (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (agree : HostQuestions.Fixed.Agrees p obs)
    (inv : Inv slots.contains root p b (t.atPC i x n spine) (t.data i s))
    {d k : Nat} {xs : List Arg}
    (rest : machine.rest x = ⟨.Call (some d) (.Fn k) xs [],site,sp⟩::code)
    (tag : Machine.marked p (.Call (some d) (.Fn k) xs []) = true)
    (deadline : t.deadline ≤ H) (returnTo : Returns p f t I)
    (allowed : room N t.deadline n h) (length : Timing 0 h n (machine.rest x) spine)
    (tail : plan p allow code = true) (stacked : stack p allow spine)
    (left : Wrapper.Pending p f [] (machine.rest x) s (Resumes p f [] spine))
    (fresh : spent machine b (t.atPC i x n spine) = false) (rs : Machine.Tape obs) :
    localGoal p b Q (inside p f i allow N H I) (t.atPC i x n spine)
      (effectAt machine (Machine.engine obs) p entry ⟨t.data i s,w,rs⟩
        (t.atPC i x n spine).live.stack) := by
  obtain ⟨next,found,after⟩ := unroll rest
  obtain ⟨g,a,pass⟩ := checked selected inv found tag fresh w rs
  obtain ⟨slot,prepared,_⟩ := Machine.checked pass
  change p.fns[i]? = some g at slot
  rw [idx] at slot
  cases slot
  obtain ⟨out,u,done⟩ := Machine.admitted pass rs w
  have complete := (exactStep prepared).mp ⟨_,done⟩
  rw [rest] at length left
  have model := hostTail left prepared (fun _ => agree) complete
  have ctrl : Raw.step machine p b {} (t.atPC i x n spine) =
      ⟨.next,.running,t.atPC i next (n+1) spine⟩ :=
    Machine.hostControl (stack := spine) rfl found pass (time found fresh)
  simp only [show (t.atPC i x n spine).live.stack = .block x :: spine from rfl,effectAt,found]
  change localGoal _ _ _ _ _ (Machine.perform p ⟨t.data i s,w,rs⟩ (.Call (some d) (.Fn k) xs []))
  unfold Suspended.data
  rw [Machine.host pass done]
  simp only [localGoal,ctrl]
  apply resume (s := out) deadline returnTo (remains allowed (Nat.le_succ _)) _ _ stacked
  · rw [after]; exact model
  · rw [after]; simp only [Timing,paths] at length ⊢; omega
  · rw [after]; exact tail

#print axioms host
end Makoto.S1.HostLive.StaticFlow.Sequence.Nested
