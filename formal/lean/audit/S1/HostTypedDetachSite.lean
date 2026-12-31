import HostTypedDetach

/-! Identify the scheduler operation from the checked parent route. -/
namespace Makoto.S1.Cooperative.Network.Typed.Detach
open Schema HostLive.StaticFlow.CellStep
open Mutex (Start)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (root)
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {V : Type} {p : Schema.Program} {b : Raw.Budget} {codes : Codes V}
    {q u c : Post.Config} {ad : Raw.Advice} {i : Nat}

def At (i : Nat) : Op := if i = 60 then .sync .TaskDetach else .ordinary

private theorem declared (ok : EchoDetach.check p = true) :
    ∃ f, p.fns[36]? = some f ∧ f.body = none ∧ f.intrinsic = some (.Sync .TaskDetach) := by
  simp only [EchoDetach.check,Bool.and_eq_true,Option.any_eq_true] at ok
  obtain ⟨f,idx,decl⟩ := ok.1.1.2
  unfold EchoDetach.declaration at decl
  split at decl <;> try contradiction
  exact ⟨f,idx,by assumption,by assumption⟩

/-- The private body cases in Post.op, unfolded by definitional equality. -/
private def interior : Stmt → Option Nat
    | ⟨.Let 37 (.Variant 4 0 [.Move 36]),56,_⟩ => some 56
    | ⟨.Let 38 (.Struct 3 []),57,_⟩ => some 57
    | ⟨.Let 37 (.Variant 4 1 [.Copy 38]),58,_⟩ => some 58
    | ⟨.Call none (.Fn 36) [.Value (.Move 39)] [],60,_⟩ => some 60
    | ⟨.Call (some 40) (.Fn 28) [.Value (.Copy 27)] [],61,_⟩ => some 61
    | _ => none

private theorem after (ok : EchoDetach.check p = true) (x : Stmt)
    (here : Post.op x = some i) (away : i ≠ 61) : decode p x = At i := by
  unfold Post.op at here
  split at here
  · cases here; obtain ⟨k,site,span⟩ := x
    cases k <;> first | rfl | contradiction
  split at here
  · cases here; obtain ⟨k,site,span⟩ := x
    cases k <;> first | rfl | contradiction
  change interior x = some i at here
  unfold interior at here
  split at here <;> cases here <;> try rfl
  all_goals try contradiction
  obtain ⟨f,idx,body,tag⟩ := declared ok
  simp [decode,idx,body,tag,At]

theorem dispatched (ok : EchoDetach.check p = true)
    (here : Post.here q.live.stack = some i) (away : i ≠ 61) :
    command Raw.machine p q = At i := by
  unfold Post.here at here
  split at here <;> try contradiction
  · rename_i w rest stack
    split at here
    · rename_i x next hit
      simp only [command,stack,hit,Option.map_some,Option.getD_some]
      exact after ok x here away
    · rename_i hit; cases here
      simp [command,stack,hit,At]
  · rename_i l rest stack
    split at here <;> cases here
    simp [command,stack,At]

#print axioms dispatched

end Makoto.S1.Cooperative.Network.Typed.Detach
