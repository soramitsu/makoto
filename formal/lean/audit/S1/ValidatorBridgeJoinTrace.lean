import ValidatorBridgeJoinHostSlots

/-! Collect the actual top-level exits during validation. Nested
    statements use the same checked joins and fuel as the walk.
    Forgetting the exit log recovers the original result on every input. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Interprocedural.Observation
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 4096

open Static

abbrev Exit := StmtKind × Option St
abbrev Report := Out × List Exit

def traceWith (visit : Check → Action) : Nat → Block → St → Option Report
  | 0,_,_ => none
  | _+1,[],s => some (⟨some s,[]⟩,[])
  | n+1,⟨k,_,_⟩::xs,s => do
    let a ← visit (scanWith visit n) k s
    match a.next with
    | none => guard xs.isEmpty; return (a,[(k,none)])
    | some u =>
      let (b,rest) ← traceWith visit n xs u
      return (⟨b.next,a.exits ++ b.exits⟩,(k,some u)::rest)

variable {p : Schema.Program} {f : Func} {route : Route} {n : Nat}
    {code : Block} {s : St} {r : Report}

theorem projected (action : Check → Action) :
    (traceWith action n code s).map Prod.fst = scanWith action n code s := by
  induction n generalizing code s with
  | zero => rfl
  | succ n ih =>
    cases code with
    | nil => rfl
    | cons stmt tail =>
      rcases stmt with ⟨k,id,span⟩
      rw [traceWith,scanWith]
      cases action (scanWith action n) k s with
      | none => rfl
      | some a =>
        simp only [Option.bind_eq_bind,Option.bind_some]
        cases a.next with
        | none => cases tail <;> rfl
        | some u =>
          simp only
          rw [← ih (code := tail) (s := u)]
          cases traceWith action n tail u <;> rfl

theorem aligned {action : Check → Action}
    (ok : traceWith action n code s = some r) : r.2.map Prod.fst = code.map (·.kind) := by
  induction n generalizing code s r with
  | zero => contradiction
  | succ n ih =>
    cases code with
    | nil => cases ok; rfl
    | cons stmt tail =>
      rcases stmt with ⟨k,id,span⟩
      simp only [traceWith,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨a,_,rest⟩ := ok
      cases h : a.next with
      | none =>
        simp only [h,Option.bind_eq_some_iff,guarded,List.isEmpty_iff,Option.pure_def,
          Option.some.injEq] at rest
        obtain ⟨_,rfl,rfl⟩ := rest
        rfl
      | some u =>
        simp only [h,Option.bind_eq_some_iff,Option.pure_def,Prod.exists,Option.some.injEq] at rest
        obtain ⟨x,rs,path,rfl⟩ := rest
        exact congrArg (k :: ·) (ih path)

theorem original (ok : traceWith (visit p f route) n code s = some r) :
    route.block p f code s = some r.1 := by
  apply scanned code (n := n)
  unfold walk
  rw [← projected,ok]
  rfl

#print axioms projected
#print axioms aligned
#print axioms original
end Makoto.S1.ValidatorBridge.Flow.Joins.Interprocedural.Observation
