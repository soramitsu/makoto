import WindowsWorkerBranches
import WindowsWorkerDenied

/-! The two prefix replays are identical through the instruction that
    precedes spawn. Recover on the None branch from that very prefix.
    The source cursor runs the identical list of answers. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {code : Codes Raw.Full.Value}
variable {entry deniedFuel : Nat} {refusal : Declined.Receipt Raw.Window}

open Lifecycle.Windows
variable {seed : Seed} {early : List (Network.Answer Raw.Full.Value)} {s : Calls.State}

def Recovery (p : Schema.Program) (entry : Nat) (b : Raw.Budget) (seed : Seed)
    (code : Codes Raw.Full.Value) (early : List (Network.Answer Raw.Full.Value))
    (n : Nat) (r : Declined.Receipt Raw.Window) :=
  let x := solo (V := Raw.Full.Value) seed r.start
  let y := tick Raw.machine p b code x (request false)
  y.pool.log = [(1,.handle none)] ∧ y.pool.rest = [] ∧ y.pool.next = 2 ∧
    Links.Trace (Links.start (V := Raw.Full.Value)) [.fail] Links.start ∧
    Links.Trace (Links.start (V := Raw.Full.Value)) [.skip] (Links.rollback Links.start 1) ∧
    (Numbering.decode (V := Raw.Full.Value) [.fail]).key y.pool.next = 2 ∧
    (Numbering.decode (V := Raw.Full.Value) [.skip]).key y.pool.next = 3 ∧
    ∃ xs : List Raw.Advice, xs.length = n ∧
      let all := early ++ Declined.replies false xs r.out
      Declined.Exits x (run Raw.machine p b code (initial Raw.machine p entry seed) all)
        r.out.value r.out.state.ticks ∧
      Declined.Exits (Network.observe Raw.machine x)
        (run Raw.source p b code (initial Raw.source p entry seed) all)
        r.out.value r.out.state.ticks

theorem recovery {n : Nat}
    (arrived : run Raw.machine p b code (initial Raw.machine p entry seed) early =
      solo seed refusal.start)
    (denied : Declined.check Raw.machine p b (solo 0 refusal.start) s false n deniedFuel =
      some refusal) :
    Recovery p entry b seed code early n refusal := by
  obtain ⟨log,rest,next,fail,rollback,unchanged,advanced,xs,len,done,source⟩ :=
    Declined.denied denied seed code
  have second := congrArg (Network.observe Raw.machine) arrived
  rw [Network.execution,Network.start] at second
  refine ⟨log,rest,next,fail,rollback,unchanged,advanced,xs,len,?_⟩
  simp only [run,List.foldl_append] at arrived second ⊢
  rw [arrived,second]
  exact ⟨done,source⟩

#print axioms recovery
end Makoto.S1.Cooperative.Network.Typed.Fork
