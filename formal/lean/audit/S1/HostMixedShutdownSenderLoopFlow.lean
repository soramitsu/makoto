import HostMixedShutdownSenderLoopRules

/-! The source check separates the sending branch from the
    early return. A fresh request can enter the loop only once. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.SendLoop
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g f : Func} {x y z : Tag}
    {s t : Store} {m u : Mem} {a : Advice} {b : Budget}
    {k : StmtKind} {i j n len : Nat} {sp : Span} {d e : Full.Change}
    {h r : Watch} {c v : Config Block} {xs ys body : Raw.Block}
    {tail : Spine Block} {l : Loop}



def readOnly : Schema.Arg → Bool
  | .Mut _ => false
  | _ => true

def marked (p : Schema.Program) :=
  HostLive.Machine.marked p (.Call (some 7) (.Fn 30) [] [])

inductive Flow : Tag → Raw.Block → Tag → Prop
  | nil (x : Tag) : Flow x [] x
  | next {x y z : Tag} {k : StmtKind} {i : Nat} {sp : Span} {xs : Raw.Block}
      (plain : linear k = true) (rule : Rule x k y) (rest : Flow y xs z) : Flow x (⟨k,i,sp⟩::xs) z
  | host {z : Tag} {i : Nat} {sp : Span} {args : List Schema.Arg} {xs : Raw.Block}
      (keep : args.all readOnly = true) (rest : Flow .status xs z) :
      Flow .body (⟨.Call (some 7) (.Fn 30) args [],i,sp⟩::xs) z
  | branch {z : Tag} {i : Nat} {sp : Span} {yes no xs : Raw.Block}
      (left : Flow .done yes .positive) (right : Flow .positive no .positive)
      (rest : Flow .positive xs z) : Flow .checked (⟨.If (.Copy 11) yes no,i,sp⟩::xs) z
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
    | ⟨.Call (some 7) (.Fn 30) args [],_,_⟩ =>
      decide (x = .body) && args.all readOnly && check n .status xs z
    | ⟨.If (.Copy 11) yes no,_,_⟩ => decide (x = .checked) &&
      check n .done yes .positive && check n .positive no .positive && check n .positive xs z
    | ⟨.While head (.Copy 5) _ _ body _,1,_⟩ => decide (x = .zero) &&
        check n .ready head .test && check n .body body .ready && check n .done xs z
    | ⟨.Return _,_,_⟩ => true
    | _ => linear st.kind && (localTag x st.kind).any fun y => check n y xs z

def valid (p : Schema.Program) := marked p && p.fns[5]?.any fun f => f.body.any fun code =>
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
      · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨⟨rfl,a⟩,b⟩ := ok
        exact .host a (ih b)
      · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨⟨⟨rfl,a⟩,b⟩,c⟩ := ok
        exact .branch (ih a) (ih b) (ih c)
      · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨⟨⟨rfl,a⟩,b⟩,c⟩ := ok
        exact .loop (ih a) (ih b) (ih c)
      · exact .ret
      simp only [Bool.and_eq_true,Option.any_eq_true] at ok
      obtain ⟨lin,y,hit,rest⟩ := ok
      cases st
      exact .next lin (localRule hit) (ih rest)

#print axioms flow
end Makoto.S1.Raw.EchoBudget.Guards.SendLoop
