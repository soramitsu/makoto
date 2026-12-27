import HostNestedLentHost
import HostLentReturn
import HostNestedPair
import HostUpgradeJoin
import HostTlsRun

/-! The credential reader borrows a key and a destination. Its size
    check runs in a separate activation while the loan stays open.
    The remaining instructions determine the budget needed to return. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Reader
open Schema Raw Full Goal Machine.VC Nested
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def request (k : Nat) : StmtKind :=
  .Call (some 2) (.Fn k) [.Shared ⟨0,[]⟩,.Mut ⟨1,[]⟩] []

def accepts (p : Schema.Program) : Block → Bool
  | [⟨.Call (some 2) (.Fn k) [.Shared ⟨0,[]⟩,.Mut ⟨1,[]⟩] [],_,_⟩,
      ⟨.Let 3 (.Use (.Copy 2)),_,_⟩,⟨.Let 4 (.Len ⟨1,[]⟩),_,_⟩,
      ⟨.Call (some 5) (.Fn 5) [.Value (.Copy 3),.Value (.Copy 4)] [],_,_⟩,
      ⟨.Return (some (.Copy 5)),_,_⟩] => Machine.marked p (request k)
  | _ => false

inductive Stage (p : Schema.Program) (g : Func) (l : Lent.Loan) (n : Nat) (s : Store) :
    Block → Prop where
  | start {code} (test : accepts p code = true) (enough : n ≤ l.tick)
    (prepared : Calls.prepare p g l.args = some s) : Stage p g l n s code
  | copied {a b c d : Nat} {w x y z : Schema.Span} (enough : n ≤ l.tick+1)
    (lengths : Goal.Complete p g s ∧ Goal.Spans p g l.args s) :
    Stage p g l n s [⟨.Let 3 (.Use (.Copy 2)),a,w⟩,⟨.Let 4 (.Len ⟨1,[]⟩),b,x⟩,
      ⟨.Call (some 5) (.Fn 5) [.Value (.Copy 3),.Value (.Copy 4)] [],c,y⟩,
      ⟨.Return (some (.Copy 5)),d,z⟩]
  | length {b c d : Nat} {x y z : Schema.Span} (enough : n ≤ l.tick+2)
    (lengths : Goal.Complete p g s ∧ Goal.Spans p g l.args s) :
    Stage p g l n s [⟨.Let 4 (.Len ⟨1,[]⟩),b,x⟩,
      ⟨.Call (some 5) (.Fn 5) [.Value (.Copy 3),.Value (.Copy 4)] [],c,y⟩,
      ⟨.Return (some (.Copy 5)),d,z⟩]
  | pair {c d : Nat} {y z : Schema.Span} (enough : n ≤ l.tick+3)
    (lengths : Goal.Complete p g s ∧ Goal.Spans p g l.args s) :
    Stage p g l n s [⟨.Call (some 5) (.Fn 5) [.Value (.Copy 3),.Value (.Copy 4)] [],c,y⟩,
      ⟨.Return (some (.Copy 5)),d,z⟩]
  | finish {d : Nat} {z : Schema.Span} (enough : n ≤ l.tick+16)
    (lengths : Goal.Complete p g s ∧ Goal.Spans p g l.args s) :
    Stage p g l n s [⟨.Return (some (.Copy 5)),d,z⟩]

variable [Meaning]

def ReturnTo (p : Schema.Program) (g : Func) (l : Lent.Loan) (I : Continue Window) :=
  ∀ v r x, Static.Has p false g.ret v → Goal.Complete p g r → Goal.Spans p g l.args r →
    Goal.Promises p g l.args r v → Goal.Delivered l.back l.up.store r (some l.dst) v x →
    Calls.shape p ⟨{l.up with store := x},l.input,l.outer,l.space+1⟩ = true →
    ∀ u k, k ≤ l.tick+17 →
      I ⟨l.caller,l.saved,k⟩ ⟨{l.up with store := x},l.input,l.outer,l.space+1⟩ u

def Open (p : Schema.Program) (g : Func) (I : Continue Window) (H : Nat)
    (c : Raw.Config Window) (m : Calls.State) : Prop :=
  ∃ l : Lent.Loan, l.tick+17 ≤ H ∧ l.views = [0] ∧ (l.back.map (·.1)).Nodup ∧
    ReturnTo p g l I ∧ ∃ x n s, c = Nested.pos (l.caller::l.saved) 6 x n [] ∧ m = l.data 6 s ∧
      Wrapper.Pending p g l.args (machine.rest x) s (fun _ => False) ∧
      Stage p g l n s (machine.rest x)

def active (p : Schema.Program) (g : Func) (I : Continue Window) (H : Nat) : Continue Window :=
  fun c m w => I c m w ∨ Open p g I H c m

def live (p : Schema.Program) (g : Func) (I : Continue Window) (H : Nat) : Continue Window :=
  timedExtend p (active p g I H) H

theorem Open.early {p : Schema.Program} {g : Func} {I : Continue Window} {H : Nat}
    {c : Raw.Config Window} {m : Calls.State} (ok : Open p g I H c m) : c.ticks < H := by
  obtain ⟨l,deadline,_,_,_,x,n,s,rfl,rfl,_,phase⟩ := ok
  change n < H
  generalize machine.rest x = code at phase
  cases phase <;> omega

#print axioms Open.early
end Makoto.S1.HostLive.StaticFlow.Sequence.Reader
