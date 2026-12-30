import HostMixedShutdownGuardsPath

/-! The prefix up to the completed first receive consumes only the
    first outer-loop ticket. Extract the continuation reserve directly
    from the worker's scanned code. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Budget} {a : Advice}
    {i n k h j : Nat} {t : Tokens} {s : Watch} {op : Op}
    {c : Config Window} {cs : List Advice}
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
open Raw.Full Raw.Full.Goal

variable {m u v : Mem} {d : Config Window} {r : Watch}
variable {xs : Block} {depth pc : Nat} {body : EchoStart.Body}

theorem suffix (x : Code p i xs n depth) (room : pc ≤ xs.length) :
    ∃ m, Code p i (xs.drop pc) m depth ∧ pc + m ≤ n := by
  induction pc generalizing xs n with
  | zero => exact ⟨_,x,by omega⟩
  | succ pc ih =>
    cases x with
    | nil => contradiction
    | cons _ after =>
      obtain ⟨m,kept,le⟩ := ih after (by simp at room;exact room)
      exact ⟨_,kept,by omega⟩

theorem innerBudget (code : Code p 7 body.code n depth)
    (room : pc ≤ body.loop.body.length) :
    ∃ m, Stack p 7 depth ((body.inside pc).map (eraseCont machine)) [999999] m ∧
      6 + pc + m ≤ n := by
  obtain ⟨_,loopAndTail,le⟩ := suffix code (by
    simp [EchoStart.Body.code] : 3 ≤ body.code.length)
  change Code p 7 (⟨body.loop.kind,3,body.loopSpan⟩::body.tail) _ _ at loopAndTail
  cases loopAndTail with
  | @cons _ _ _ _ size costTail plan rest =>
    have loop : Fits p 7 (.loop body.loop.raw) size depth := plan {}
    cases loop with
    | @loop _ _ h z k _ tested first inside =>
      have eq : k = 1000000 := (Option.some.inj (show some 1000000 = some k from tested)).symm
      subst k
      have high : 1 ≤ h := by
        change Code p 7 [_] h depth at first
        cases first
        omega
      have charge : cost 1000000 h z = cost 999999 h z + (1+h+z) := oneMore
      change Code p 7 body.loop.body z depth at inside
      obtain ⟨m,tail,lower⟩ := suffix inside room
      refine ⟨m + (cost 999999 h z + (costTail+0)),?_,by omega⟩
      exact .block tail (.loop first inside (.block rest .empty))

#print axioms suffix
#print axioms innerBudget
end Makoto.S1.Raw.EchoBudget.Guards
