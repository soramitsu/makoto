import HostTypedHeightStep

/-! The possible push is observable at depth zero. When that dry run
    hits a depth fault the required height is the number of frames
    after a push. Otherwise the tick needs no stack budget. -/
namespace Makoto.S1.Cooperative.Network.Typed.Charge.Height
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program}
    {c : Codes V} {s : System C V} {a : Answer V} {k n d : Nat}

def Law (height : Nat) (ref : System C V) (g : Nat → System C V) :=
  ref.pool.stop ≠ .fault .depth ∧
  ∀ d, (height ≤ d → g d = ref) ∧ (d < height → (g d).pool.stop = .fault .depth)

def depthFault (s : System C V) : Bool :=
  match s.pool.stop with
  | .fault .depth => true
  | _ => false

theorem detected : depthFault s = true ↔ s.pool.stop = .fault .depth := by
  unfold depthFault
  split <;> simp_all

variable [DecidableEq V]

private theorem safe (active : s.pool.stop = .live)
    {op : Op} {e : Raw.Event C} (ok : e.status ≠ .abort .depth) :
    (commit cur p c s a op e).pool.stop ≠ .fault .depth := by
  let r := {s.pool with spent := e.state.ticks}
  have start : Registry.Simulation.Local r := .inl active
  have res := Registry.Simulation.classified start c a op e.status e.mark
  change (transit c r a op e.status e.mark).stop ≠ .fault .depth
  rcases res with (live|dead|invalid)|⟨_,_,done⟩|⟨why,aborted,fault⟩
  · simp [live]
  · simp [dead]
  · simp [invalid]
  · simp [done]
  intro clash
  cases Terminal.fault.inj (fault.symm.trans clash)
  exact ok aborted

def predict (cap : Nat) (g : Nat → System C V) :=
  if depthFault (g 0) then cap else 0

private theorem action (op : Op) (e : Nat → Raw.Event C) (active : s.pool.stop = .live)
    (positive : 0 < n) (rule : Event n e) :
    let f := fun d => commit cur p c s a op (e d)
    Law (predict n f) (f n) f := by
  let f := fun d => commit cur p c s a op (e d)
  have paid : (f n).pool.stop ≠ .fault .depth := safe active rule.1
  refine ⟨paid,?_⟩
  change ∀ d, (predict n f ≤ d → f d = f n) ∧ (d < predict n f → (f d).pool.stop = .fault .depth)
  rcases rule.2 with same | push
  · have gratis : predict n f = 0 := by
      apply if_neg
      intro h
      apply paid
      have eq : f 0 = f n := congrArg (commit cur p c s a op) (same 0)
      rw [← eq]
      exact detected.mp h
    rw [gratis]
    exact fun d => ⟨fun _ => congrArg (commit cur p c s a op) (same d),fun low => by omega⟩
  have abort : ∀ d, d < n → (f d).pool.stop = .fault .depth := by
    intro d small
    simp only [f,commit,(push d).1 small,transit]
  have cost : predict n f = n := if_pos (detected.mpr (abort 0 positive))
  rw [cost]
  exact fun d => ⟨fun room => congrArg (commit cur p c s a op) ((push d).2 room),abort d⟩

def cap (s : System C V) :=
  match s.stack s.pool.current.id with
  | none => 0
  | some x => x.saved.length+2

omit [DecidableEq V] in
private theorem fixed (s : System C V) (ok : s.pool.stop ≠ .fault .depth) (n : Nat) :
    Law (predict n (fun _ => s)) s (fun _ => s) := by
  have free : predict n (fun _ => s) = 0 := if_neg (fun test => ok (detected.mp test))
  rw [free]
  exact ⟨ok,fun _ => ⟨fun _ => rfl,fun low => by omega⟩⟩

theorem one (cur : Raw.Cursor C) (p : Schema.Program) (k : Nat) (c : Codes V)
    (s : System C V) (a : Answer V) (ok : s.pool.stop ≠ .fault .depth) :
    let g := fun d => tick cur p ⟨k,d⟩ c s a
    Law (predict (cap s) g) (g (cap s)) g := by
  unfold tick
  cases active : s.pool.stop <;> try exact fixed s ok (cap s)
  cases item : s.stack s.pool.current.id with
  | none =>
    exact fixed {s with pool := invalid s.pool} (by simp [invalid]) (cap s)
  | some q =>
    have h : cap s = q.saved.length+2 := by simp [cap,item]
    simp only [h]
    let op := command cur p q
    exact action op _ active (by omega)
      (event cur p k (advise s.pool a op) {q with ticks := s.pool.spent})

#print axioms detected
#print axioms one
end Makoto.S1.Cooperative.Network.Typed.Charge.Height
