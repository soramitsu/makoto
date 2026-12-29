import HostLentLengths

/-! Keep the saved continuation and the caller's exact loan targets
    until the copied status returns. One tick issues the request and
    a second tick collects the output. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Lent
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {entry f g : Func} {b : Raw.Budget}
  {c : Raw.Config Window} {s out : Store} {vs : List Full.Value}
  {h : Wrapper.Head} {a : Site} {t : Host.State} {rows : List Obligation}
  {i j n d H : Nat} {obs : Machine.Obs} {input : Calls.Oracle} {w u : Effects.World}
  {I : Continue Window} {Q : Machine.Goal Window}
  {root : Origin} {slots : List Nat}

structure Loan where
  caller : Raw.Frame Window
  saved : List (Raw.Frame Window)
  up : Calls.Act
  outer : List Calls.Act
  dst : Nat
  input : Calls.Oracle
  space : Nat
  views : List Nat
  back : Calls.Targets
  args : List Full.Value
  tick : Nat

def Loan.begin (l : Loan) (j : Nat) (h : Wrapper.Head) : Raw.Config Window :=
  ⟨Raw.start machine j h.body,l.caller::l.saved,l.tick⟩

def Loan.next (l : Loan) (j : Nat) (h : Wrapper.Head) : Raw.Config Window :=
  Machine.after (l.begin j h) ⟨h.body,1⟩ []

def Loan.data (l : Loan) (j : Nat) (s : Store) : Calls.State :=
  ⟨⟨j,s,l.views,l.back,some l.dst⟩,l.input,l.up::l.outer,l.space⟩

variable [Meaning] {l : Loan} {m : Calls.State}

def Continues (p : Schema.Program) (g : Func) (l : Loan) (I : Continue Window) :=
  ∀ v r x, Static.Has p false g.ret v → Goal.Complete p g r → Goal.Spans p g l.args r →
    Goal.Promises p g l.args r v → Goal.Delivered l.back l.up.store r (some l.dst) v x →
    Calls.shape p ⟨{l.up with store := x},l.input,l.outer,l.space+1⟩ = true →
    ∀ u, I ⟨l.caller,l.saved,l.tick+2⟩ ⟨{l.up with store := x},l.input,l.outer,l.space+1⟩ u

def Returned (p : Schema.Program) (g : Func) (h : Wrapper.Head) (l : Loan) (out : Store) :=
  ∃ v, Full.readOperand out (.Copy h.dst) = some (v,out) ∧
    Goal.Complete p g out ∧ Goal.Spans p g l.args out ∧ Goal.Promises p g l.args out v

def Open (p : Schema.Program) (j : Nat) (g : Func) (h : Wrapper.Head) (I : Continue Window)
    (H : Nat) (c : Raw.Config Window) (m : Calls.State) :=
  ∃ l : Loan, l.tick + 2 ≤ H ∧ (l.back.map (·.1)).Nodup ∧ Continues p g l I ∧
    ((c = l.begin j h ∧ ∃ s, m = l.data j s ∧ Calls.prepare p g l.args = some s ∧
      Static.Admissible p g l.args ∧ Goal.Requires p g l.args) ∨
     (c = l.next j h ∧ ∃ out, m = l.data j out ∧ Returned p g h l out))

def live (p : Schema.Program) (j : Nat) (g : Func) (h : Wrapper.Head) (I : Continue Window)
    (H : Nat) : Continue Window :=
  fun c m w => I c m w ∨ Open p j g h I H c m

theorem Open.early (here : Open p j g h I H c m) : c.ticks < H := by
  obtain ⟨l,bound,_,_,⟨rfl,_⟩ | ⟨rfl,_⟩⟩ := here
  · change l.tick < H; omega
  · change l.tick+1 < H; omega

theorem close (selected : selection p slots = true) (idx : p.fns[j]? = some g)
    (inv : Inv slots.contains root p b (l.next j h) (l.data j out))
    (keys : (l.back.map (·.1)).Nodup) (cont : Continues p g l I)
    (done : Returned p g h l out) (fresh : spent machine b (l.next j h) = false)
    (rs : Machine.Tape obs) :
    localGoal p b Q (live p j g h I H) (l.next j h)
      (effectAt machine (Machine.engine obs) p entry ⟨l.data j out,w,rs⟩
        (l.next j h).live.stack) := by
  obtain ⟨v,read,complete,spans,post⟩ := done
  apply loanReturn (x := ⟨h.body,1⟩) (spine := []) (source := h.dst) (next := ⟨h.body,2⟩)
    (site := h.last) (sp := h.atReturn) selected inv idx rfl rfl rfl keys rfl rfl read fresh rs
  intro x value delivered shape
  exact .inl (cont v out x value complete spans post delivered shape w)

#print axioms close
end Makoto.S1.HostLive.StaticFlow.Sequence.Lent
