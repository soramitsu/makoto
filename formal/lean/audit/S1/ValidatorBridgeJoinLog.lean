import ValidatorBridgeJoinObserved

/-! Capture statement exits in return order. During loop inference
    keep only the converged pass. The Rust validator suppresses
    diagnostics on earlier passes and revisits the fixed point. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Nested
open Schema Raw Raw.Full Static
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

abbrev Row := Nat × Nat × Interprocedural.Observation.Exit

structure Log (α : Type) where
  run : Option (α × List Row)

instance : Monad Log where
  pure x := ⟨some (x,[])⟩
  bind x f := ⟨do
    let (a,xs) ← x.run
    let (b,ys) ← (f a).run
    return (b,xs ++ ys)⟩

variable {α β : Type}

def lift (x : Option α) : Log α := ⟨x.map (·,[])⟩
def emit (row : Row) : Log Unit := ⟨some ((),[row])⟩
def erase (x : Log α) := x.run.map Prod.fst

theorem lifted (x : Option α) : erase (lift x) = x := by cases x <;> rfl

theorem ready (x : α) : erase (pure x) = some x := rfl

theorem emitted (r : Row) : erase (emit r) = some () := rfl

theorem sequenced (x : Log α) (f : α → Log β) :
    erase (x >>= f) = (erase x >>= fun a => erase (f a)) := by
  obtain ⟨_|⟨a,rows⟩⟩ := x
  · rfl
  change (do
    let (b,ys) ← (f a).run
    some (b,rows ++ ys) : Option (β × List Row)).map Prod.fst = (f a).run.map Prod.fst
  cases (f a).run <;> rfl

abbrev Trace := Block → St → Log Out

def pass (p : Schema.Program) (f : Func) (head : St → Log Out) (cond : Schema.Operand)
    (body : St → Log Out) (pre : St) : Log Round := do
  let h ← head pre
  lift (guard (h.exits.all fun x => x.2.1 != 0))
  let some a := h.next | return ⟨[],[],outer h.exits⟩
  let (t,u) ← lift (Static.operand p f a cond)
  lift (guard (t = .Bool))
  let b ← body u
  return ⟨b.next.toList ++ here false b.exits,u :: here true b.exits,outer h.exits ++ outer b.exits⟩

def rounds (step : St → Log Round) : Nat → St → Log Round
  | 0,_ => lift none
  | n+1,s => ⟨do
    let (r,xs) ← (step s).run
    let t ← r.back.foldlM pair s
    if t = s then some (r,xs) else (rounds step n t).run⟩

theorem passed (p : Schema.Program) (f : Func) (a : St → Log Out) (o : Schema.Operand)
    (b : St → Log Out) (s : St) :
    erase (pass p f a o b s) = round p f (fun u => erase (a u)) o (fun u => erase (b u)) s := by
  simp only [pass,sequenced,lifted,round]
  congr 1
  funext h
  congr 1
  funext z
  cases h.next <;> simp only [sequenced,lifted,ready,Option.pure_def]

theorem fixed (step : St → Log Round) (n : Nat) (s : St) :
    erase (rounds step n s) = iterate (fun x => erase (step x)) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [rounds,iterate]
    simp only [erase]
    cases (step s).run with
    | none => rfl
    | some a =>
      obtain ⟨r,xs⟩ := a
      simp only [Option.bind_eq_bind,Option.map_some,Option.bind_some]
      cases r.back.foldlM pair s with
      | none => rfl
      | some t =>
        simp only [Option.bind_some]
        split
        · rfl
        exact ih t

#print axioms sequenced
#print axioms passed
#print axioms fixed
end Makoto.S1.ValidatorBridge.Flow.Joins.Nested
