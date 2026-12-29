import DataCallGuardRunEffects

/-! A projection of the observable return or exact refusal. Driver
    fuel is checked before a step would be charged. A frame pop
    consumes one driver turn without charging a program step. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Swap.Exec
open Schema Goal
open Generic (array octet byteOk inputSize)
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

inductive Report where
  | done (ticks : Nat) (value : Value) (slice : Option Value)
  | refused (fault : Fault) (site ticks : Nat)

def report : Calls.Result → Report
  | .success out => .done out.state.ticks out.value out.memory.live.store.locals[0]?
  | .rejected why site ticks => .refused why site ticks

def pay (b : Budget) (n site ticks : Nat) (later : Report) : Report :=
  if n = 0 then .refused .limit site ticks
  else if b.steps ≤ ticks then .refused .limit site (ticks+1) else later

def pop (n ticks : Nat) (later : Report) : Report :=
  if n = 0 then .refused .limit 0 ticks else later

abbrev seenAt (b : Budget) (n : Nat) (c : Config Window) (m : Store) : Report :=
  report (drive machine engine P F b n c (mem b m))

variable {b : Budget} {c z : Config Window} {s t : Store} {a : Advice}
  {n ticks site : Nat} {mark : Mark} {rc : Report}

theorem before (q : Calls.Result) (d : Change) : report (q.before d) = report q := by
  cases q <;> rfl

structure Paid (c : Config Window) (site ticks : Nat) : Prop where
  clock : c.ticks = ticks
  number : place machine c.live.stack = site
  spentAt : ∀ b, spent machine b c = decide (b.steps ≤ ticks)

theorem turn (atPC : Paid c site ticks)
    (effect : effectAt machine engine P F (mem b s) c.live.stack = .ok {data := mem b t,advice := a})
    (shape : typed P F t = true)
    (next : ticks < b.steps → step machine P b a c = ⟨mark,.running,z⟩)
    (later : seenAt b (n-1) z t = rc) :
    seenAt b n c s = pay b n site ticks rc := by
  cases n with
  | zero => simp only [seenAt,report,drive,pay,if_true,atPC.number,atPC.clock]; rfl
  | succ n =>
    by_cases full : b.steps ≤ ticks
    · simp only [seenAt,drive,pay,Nat.succ_ne_zero,if_false,atPC.spentAt,full,
        decide_true,if_true,report,atPC.number,atPC.clock]
      rfl
    · simp only [seenAt,drive,pay,Nat.succ_ne_zero,if_false,atPC.spentAt,full,decide_false,
        Bool.false_eq_true,effect,shaped b t shape,if_true,next (by omega),before]
      exact later

theorem bad (atPC : Paid c site ticks)
    (effect : effectAt machine engine P F (mem b s) c.live.stack = .error .bounds) :
    seenAt b n c s = pay b n site ticks (.refused .bounds site (ticks+1)) := by
  cases n with
  | zero => simp only [seenAt,report,drive,pay,if_true,atPC.number,atPC.clock]; rfl
  | succ n =>
    by_cases full : b.steps ≤ ticks <;>
      simp only [seenAt,drive,pay,Nat.succ_ne_zero,if_false,atPC.spentAt,full,
        decide_true,decide_false,Bool.false_eq_true,if_true,effect,report,atPC.number,atPC.clock] <;> rfl

theorem early (k : Nat) (small : k < 3) :
    Paid (cfg k) k k ∧
    ∀ b : Budget, k < b.steps → step machine P b {} (cfg k) = ⟨.next,.running,cfg (k+1)⟩ := by
  have choices : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have paid : Paid (cfg k) k k := by
    rcases choices with rfl|rfl|rfl <;> exact ⟨rfl,rfl,fun _ => rfl⟩
  refine ⟨paid,?_⟩
  intro b room
  have openNext : ¬ b.steps < k+1 := by omega
  rcases choices with rfl|rfl|rfl <;>
    simp [step,cfg,dispatch,machine,Raw.advance,root,body,fetch,locking,plan,atom,act,openNext]

theorem branchPc (flag : Bool) (room : 3 < b.steps) :
    step machine P b {condition := flag} (cfg 3) = ⟨.enter,.running,arm flag 0⟩ := by
  have openNext : ¬ b.steps < 4 := by omega
  cases flag <;> simp [step,cfg,arm,dispatch,machine,Raw.advance,root,body,fetch,locking,plan,act,
    openNext,moving,Config.set,call]

theorem swapPc (room : 4 < b.steps) :
    step machine P b {} (arm true 0) = ⟨.next,.running,arm true 1⟩ := by
  have openNext : ¬ b.steps < 5 := by omega
  have fn : P.fns[0]? = some Exchange.swap := rfl
  have none : Exchange.swap.body = none := rfl
  simp [step,arm,dispatch,machine,Raw.advance,fetch,locking,plan,act,call,openNext,invoke,fn,none]

#print axioms turn
#print axioms bad
#print axioms early
#print axioms branchPc
#print axioms swapPc
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Swap.Exec
