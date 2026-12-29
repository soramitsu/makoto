import ValidatorBridgeJoinHost

/-! A complete ordinary-call route, including workspace arguments
    and constant byte slices. These particular loan rules have no
    outstanding conditions at execution time. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

namespace Interprocedural

def acceptsAt (p : Schema.Program) (f : Func) (route : Route) (fuel : Nat) : Bool :=
  Calls.declared p f && match f.body with
  | some code => match walk p f route fuel code (Static.begin f) with
    | some ⟨none,[]⟩ => true
    | _ => false
  | none => false

variable {p : Schema.Program} {f : Func} {route : Route} {fuel : Nat}

theorem terminal (ok : acceptsAt p f route fuel = true) :
    Calls.declared p f = true ∧ ∃ code, f.body = some code ∧
      route.block p f code (Static.begin f) = some ⟨none,[]⟩ := by
  obtain ⟨decl,test⟩ := Bool.and_eq_true_iff.mp ok
  split at test
  · rename_i code body
    split at test
    · rename_i good
      exact ⟨decl,code,body,scanned code good⟩
    contradiction
  contradiction

namespace Ordinary

def rule := Goal.otherwise Goal.handed (Calls.sureWith true)

theorem lawful : Goal.Lawful rule :=
  Goal.otherwiseLend Goal.handedLend (Calls.sureWithLend true)

def all (p : Schema.Program) (fuel : Nat) : Bool :=
  p.fns.all fun g => g.body.isNone || acceptsAt p g (.ordinary rule) fuel

theorem checked {r : Calls.Rule} (ok : acceptsAt p f (.ordinary r) fuel = true) :
    Calls.function r p f = true := by
  obtain ⟨decl,code,body,run⟩ := terminal ok
  change Calls.block r p f code (Static.begin f) = some ⟨none,[]⟩ at run
  simp only [Calls.function,decl,body,run,Bool.true_and]

theorem accepted (ok : all p fuel = true) : Calls.accepts rule p = true := by
  apply List.all_eq_true.mpr
  intro g inside
  exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok g inside)).imp id checked)

def Safe (p : Schema.Program) (i : Nat) (f : Func) : Prop :=
  ∀ args, Static.Admissible p f args → ∀ b n (input : Calls.Oracle),
    (∃ out, Calls.enter p i args b n input = .success out ∧
      Calls.Ensures p i args b n out input ∧ Calls.Lengths p f args out) ∨
      ∃ why site ticks, Calls.enter p i args b n input = .rejected why site ticks ∧
        why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]

theorem safe {i : Nat} {code : Block} (ok : all p fuel = true)
    (index : p.fns[i]? = some f) (body : f.body = some code) : Safe p i f := by
  intro args good b n input
  have pass := accepted ok
  rcases Calls.outcome (b := b) (n := n) (input := input) lawful pass index body good
      (fun _ _ _ => Calls.noDuty) with ⟨out,run⟩ | bad
  · refine .inl ⟨out,run,Calls.ensured run,?_⟩
    have depth : 0 < b.depth := by
      cases Nat.eq_zero_or_pos b.depth with
      | inl zero => simp [Calls.enter,zero] at run
      | inr pos => exact pos
    have checked := Calls.checkedAll pass i f index (by simp [body])
    obtain ⟨_,begins⟩ := Calls.begun checked index body good depth
    exact Calls.lengths lawful pass begins Calls.noDuty run
  exact .inr bad

#print axioms terminal
#print axioms lawful
#print axioms checked
#print axioms accepted
#print axioms safe
end Ordinary
end Interprocedural
end Makoto.S1.ValidatorBridge.Flow.Joins
