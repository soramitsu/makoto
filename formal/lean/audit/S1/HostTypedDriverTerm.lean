import HostTypedDriverEval
import DataStreamDecision

/-! Compute an integer data value in a verification condition. An
    application supplies a value and a proposition in the original
    logic. We preserve its value here and never rewrite its truth. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Calls.Series.Control (choice)

def alias (x : Name) : List Term → Option Term
  | [] => none
  | .bin .eq a b :: hs =>
    if a = .var x then some b else if b = .var x then some a else alias x hs
  | _::hs => alias x hs

def gather (run : Term → Option Int) : Term → Option (List Int)
  | .nil => some []
  | .cons a rest => do return (← run a) :: (← gather run rest)
  | _ => none

def value (p : Schema.Program) (hs : List Term) : Nat → Term → Option Int
  | 0,_ => none
  | n+1,t =>
    let run := value p hs n
    match t with
    | .int x => some x
    | .var x => do run (← alias x hs)
    | .bin op a b => do compute op (← run a) (← run b)
    | .neg a => do return -(← run a)
    | .ite c a b => do run (if (← choice hs c) then a else b)
    | .app i args => do invoke p (eval p n) i (← gather run args)
    | _ => none

variable [M : Meaning] {p : Schema.Program} {ρ : Valuation} {hs : List Term}
    {a t : Term} {z : Int}

theorem aliased {x : Name} (facts : ∀ h ∈ hs, h.holds p ρ)
    (ok : alias x hs = some a) : ρ x = a.val p ρ := by
  induction hs with
  | nil => contradiction
  | cons b tail ih =>
    have next := ih (fun h mem => facts h (List.mem_cons_of_mem _ mem))
    have held := facts b List.mem_cons_self
    cases b <;> try exact next ok
    case bin op u v =>
      cases op <;> try exact next ok
      rw [alias] at ok
      rw [Term.holdsEq] at held
      split at ok
      · rename_i pos
        rw [pos,Term.valVar] at held
        cases ok
        exact held
      split at ok
      · rename_i pos
        rw [pos,Term.valVar] at held
        cases ok
        exact held.symm
      exact next ok

theorem gathered {run : Term → Option Int} {xs : List Int}
    (ih : ∀ {t z}, run t = some z → t.val p ρ = .int z)
    (ok : gather run t = some xs) : (t.val p ρ).children = xs.map Image.int := by
  induction t generalizing xs <;> try contradiction
  case nil => cases ok; rfl
  case cons u v _ next =>
    simp only [gather,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨x,ex,ys,ey,rfl⟩ := ok
    rw [Term.valCons,Image.childrenNode,ih ex,next ey,List.map_cons]

theorem valued (eqs : Follows p M) (facts : ∀ h ∈ hs, h.holds p ρ)
    {n : Nat} (ok : value p hs n t = some z) : t.val p ρ = .int z := by
  induction n generalizing t z with
  | zero => contradiction
  | succ n ih =>
    rw [value.eq_def] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    · cases ok; rfl
    · obtain ⟨u,found,hit⟩ := Option.bind_eq_some_iff.mp ok
      exact (aliased facts found).trans (ih hit)
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨x,ex,y,ey,hit⟩ := ok
      rw [Term.valBin,ih ex,ih ey,Image.numInt,Image.numInt,computed hit]
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨x,ex,rfl⟩ := ok
      rw [Term.valNeg,ih ex,Image.numInt]
    · obtain ⟨bit,sel,hit⟩ := Option.bind_eq_some_iff.mp ok
      rw [Term.valIte]
      cases bit
      · rw [if_neg (mt (Calls.Series.Control.chosen sel facts).mp Bool.false_ne_true)]
        exact ih hit
      · rw [if_pos ((Calls.Series.Control.chosen sel facts).mpr rfl)]
        exact ih hit
    · obtain ⟨xs,args,hit⟩ := Option.bind_eq_some_iff.mp ok
      rw [Term.valApp,gathered (fun pass => ih pass) args]
      exact invoked eqs (faithful eqs n) hit

#print axioms aliased
#print axioms gathered
#print axioms valued
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Driver
