import WindowsInvocationVerify

/-! Consume exactly the requested number of consecutive argument-free
    task yields. Each must switch, even when only one task is runnable.
    No instruction is skipped on the zero-length path. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def scan (p : Schema.Program) (b : Raw.Budget) :
    Nat → Raw.Config Raw.Window → Option (Raw.Config Raw.Window)
  | 0,cfg => some cfg
  | k+1,cfg => do
    guard (yieldSite p cfg)
    let e := Raw.step Raw.machine p b {moreTasks := true, switches := true} cfg
    guard (e.status = .switched ∧ e.mark = .yield)
    scan p b k e.state

structure Pause (p : Schema.Program) (b : Raw.Budget)
    (cfg next : Raw.Config Raw.Window) : Prop where
  site : yieldSite p cfg = true
  command : Network.command Raw.machine p cfg = .sync .TaskYield
  control : ∀ other, Raw.step Raw.machine p b {moreTasks := other, switches := true} cfg =
    ⟨.yield,.switched,next⟩
  tick : next.ticks = cfg.ticks + 1

inductive Yields (p : Schema.Program) (b : Raw.Budget) :
    Nat → Raw.Config Raw.Window → Raw.Config Raw.Window → Prop where
  | nil (cfg) : Yields p b 0 cfg cfg
  | cons {k cfg next last} : Pause p b cfg next → Yields p b k next last →
      Yields p b (k+1) cfg last

variable {p : Schema.Program} {b : Raw.Budget} {k : Nat} {cfg last : Raw.Config Raw.Window}

theorem pauseStep (site : yieldSite p cfg = true)
    (ok : (Raw.step Raw.machine p b {moreTasks := true, switches := true} cfg).status =
      .switched) :
    Pause p b cfg (Raw.step Raw.machine p b {moreTasks := true, switches := true} cfg).state := by
  have defined := site
  unfold yieldSite at defined
  split at defined <;> try contradiction
  split at defined <;> try contradiction
  split at defined <;> try contradiction
  split at defined <;> try contradiction
  refine ⟨site,?_,?_,?_⟩
  · simp_all only [Network.command,Option.map_some,Option.getD_some,Network.decode]
  · intro other
    simp_all only [Raw.step,Raw.dispatch,Raw.fetch,Raw.locking,Bool.false_and,
      Bool.false_eq_true,ite_false,Raw.plan,Raw.invoke]
    split at ok
    · contradiction
    split <;> first | contradiction | rfl
  · simp_all only [Raw.step,Raw.dispatch,Raw.fetch,Raw.locking,Bool.false_and,
      Bool.false_eq_true,ite_false,Raw.plan,Raw.invoke]
    split <;> rfl

theorem scanned : scan p b k cfg = some last ↔ Yields p b k cfg last := by
  induction k generalizing cfg with
  | zero =>
    constructor
    · intro ok; cases ok; exact .nil _
    · intro path; cases path; rfl
  | succ k ih =>
    simp only [scan,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded]
    constructor
    · rintro ⟨_,site,_,⟨ok,_⟩,tail⟩
      exact .cons (pauseStep site ok) (ih.mp tail)
    · intro path
      cases path with
      | cons head tail =>
        refine ⟨⟨⟩,head.site,⟨⟩,?_,?_⟩
        · rw [head.control]
          exact ⟨rfl,rfl⟩
        · rw [head.control]
          exact ih.mpr tail

theorem Yields.ticks (path : Yields p b k cfg last) : last.ticks = cfg.ticks + k := by
  induction path with
  | nil => rfl
  | cons head _ ih => rw [ih,head.tick]; omega

#print axioms pauseStep
#print axioms scanned
#print axioms Yields.ticks
end Makoto.S1.Cooperative.Network.Typed.Fork.Pauses
