import TopPaths

/-! Preserve the original generated program as a separate comparison object.
For the derived program, expose the two Sail PC choices as explicit branches
and erase only the identity marker for unmatched propagation. -/
namespace NiuePay.TopControl
set_option autoImplicit false

def expose : Tree → Tree
  | .ret a b => .ret a b
  | .propagate => .propagate
  | .stop => .stop
  | .outside why => .outside why
  | .reset t => .reset (expose t)
  | .write r x t => .write r x (expose t)
  | .test x y n => .test x (expose y) (expose n)
  | .call op args y n => .call op args (expose y) (expose n)
  | .advance true t => .advance true (expose t)
  | .advance false t => .test (.eq (.reg .enc) (.lit 2))
      (.write .pc (.add64 (.reg .pc) (.lit 2)) (expose t)) (.advance true (expose t))
  | .unmatched t => expose t
  | .discard t => .discard (expose t)

variable {α β : Type}

theorem eval_expose (invoke : Invoke α) (t : Tree) (f : Frame α) :
    eval invoke (expose t) f = eval invoke t f := by
  induction t generalizing f with
  | ret | propagate | stop | outside | discard => simp [eval,expose]
  | write _ _ _ ih | reset _ ih | unmatched _ ih => simp [eval,expose,ih]
  | test _ _ _ ih jh => simp [eval,expose,ih,jh]
  | call op args y n ih jh =>
    simp only [eval,expose]
    cases invoke op (args.map (val f)) f.world <;> simp [ih,jh]
  | advance b t ih =>
    cases b
    · by_cases h : f.world.reg .enc = 2 <;> simp [eval,expose,ih,val,increment,h]
    · simp [eval,expose,ih]

def exposed (p : Program) : Program := fun proc => expose (p proc)

theorem run_expose (p : Program) (ext : Handler α) (depth : Nat) :
    run (exposed p) ext depth = run p ext depth := by
  induction depth with
  | zero => funext proc args w; rfl
  | succ n ih =>
    funext proc args w
    simp only [run,ih]
    exact eval_expose _ _ _

theorem replacement {replacement : Program} (eq : replacement = exposed sail)
    (ext : Handler α) (depth : Nat) :
    run replacement ext depth = run sail ext depth := by
  rw [eq,run_expose]

theorem linked_replacement {replacement : Program} (eq : replacement = exposed sail)
    (decode : Decode β) (deq : ∀ isa word see, decode true isa word see = decode false isa word see)
    (body : Resume α β) (other : Handler α) (depth : Nat) :
    run replacement (link decode body other true) depth =
      run sail (link decode body other false) depth := by
  have hd : decode true = decode false := by
    funext isa word see
    exact deq isa word see
  have hl : link decode body other true = link decode body other false := by
    unfold link
    rw [hd]
  rw [hl,eq,run_expose]

end NiuePay.TopControl

