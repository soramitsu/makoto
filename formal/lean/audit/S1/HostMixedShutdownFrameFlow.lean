import HostMixedShutdownFrameRules

/-! Verify branch joins and the parser loop, accepting only ordinary
    local statements, a copied condition, this loop and returns. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.FrameLoop
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g f : Func} {x y z : Tag}
    {s t : Store} {m u : Mem} {a : Advice} {b : Budget}
    {k : StmtKind} {i j n : Nat} {sp : Span} {d e : Full.Change}
    {h r : Watch} {c v : Config Block} {xs ys body : Raw.Block}
    {tail : Spine Block} {l : Loop}

inductive Flow : Tag → Raw.Block → Tag → Prop
  | nil (x : Tag) : Flow x [] x
  | next {x y z : Tag} {k : StmtKind} {i : Nat} {sp : Span} {xs : Raw.Block}
      (plain : linear k = true) (rule : Rule x k y) (rest : Flow y xs z) : Flow x (⟨k,i,sp⟩::xs) z
  | branch {x z : Tag} {i j : Nat} {sp : Span} {yes no xs : Raw.Block}
      (ok : stable x = true) (left : Flow x yes (joinTag x)) (right : Flow x no (joinTag x))
      (rest : Flow (joinTag x) xs z) : Flow x (⟨.If (.Copy j) yes no,i,sp⟩::xs) z
  | loop {z : Tag} {sp : Span} {head body xs : Raw.Block} {inv : List Clause}
      {dec : List Schema.Spec} {unroll : Bool}
      (test : Flow .ready head .test) (iter : Flow .body body .ready)
      (rest : Flow .done xs z) :
      Flow .zero (⟨.While head (.Copy 5) inv dec body unroll,1,sp⟩::xs) z
  | ret {x z : Tag} {arg : Option Schema.Operand} {i : Nat} {sp : Span} {xs : Raw.Block} :
      Flow x (⟨.Return arg,i,sp⟩::xs) z

def check : Nat → Tag → Raw.Block → Tag → Bool
  | 0,_,_,_ => false
  | _+1,x,[],z => decide (x = z)
  | n+1,x,st::xs,z =>
    match st with
    | ⟨.If (.Copy _) yes no,_,_⟩ => stable x && check n x yes (joinTag x) &&
        check n x no (joinTag x) && check n (joinTag x) xs z
    | ⟨.While head (.Copy 5) _ _ body _,1,_⟩ => decide (x = .zero) &&
        check n .ready head .test && check n .body body .ready && check n .done xs z
    | ⟨.Return _,_,_⟩ => true
    | _ => linear st.kind && (localTag x st.kind).any fun y => check n y xs z

def valid (p : Schema.Program) := p.fns[20]?.any fun f => f.body.any fun code =>
  check 32 .start code .done

theorem flow (ok : check n x xs z = true) : Flow x xs z := by
  induction n generalizing x xs z with
  | zero => contradiction
  | succ n ih =>
    cases xs with
    | nil =>
      simp only [check,decide_eq_true_eq] at ok
      cases ok
      exact .nil _
    | cons st xs =>
      unfold check at ok
      split at ok
      · simp only [Bool.and_eq_true] at ok
        exact .branch ok.1.1.1 (ih ok.1.1.2) (ih ok.1.2) (ih ok.2)
      · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨⟨⟨rfl,a⟩,b⟩,c⟩ := ok
        exact .loop (ih a) (ih b) (ih c)
      · exact .ret
      simp only [Bool.and_eq_true,Option.any_eq_true] at ok
      obtain ⟨lin,y,hit,rest⟩ := ok
      cases st
      exact .next lin (localRule hit) (ih rest)

#print axioms flow
end Makoto.S1.Raw.EchoBudget.Guards.FrameLoop
