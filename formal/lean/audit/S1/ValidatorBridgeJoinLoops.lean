import ValidatorBridgeJoinPaths

/-! Run the validator joins on each back edge, including all rounds
    before convergence. A pass may refine either the loop header or
    its body. It must report the same exits when it succeeds. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

open Static

abbrev Refines {α : Type} (a b : St → Option α) :=
  ∀ {s t}, a s = some t → b s = some t

variable {p : Schema.Program} {f : Func}

theorem roundOf {a b c d : St → Option Out} {cond : Operand}
    (head : Refines a b) (body : Refines c d) :
    Refines (round p f a cond c) (round p f b cond d) := by
  intro s r ok
  simp only [round,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at ok ⊢
  obtain ⟨out,h,u,guardH,more⟩ := ok
  refine ⟨out,head h,u,guardH,?_⟩
  split at more
  · simp only [Option.bind_eq_some_iff,Prod.exists] at more ⊢
    obtain ⟨ty,x,read,v,test,y,run,endAt⟩ := more
    exact ⟨ty,x,read,v,test,y,body run,endAt⟩
  · rename_i missing
    cases h' : out.next with
    | none => simpa only [h'] using more
    | some val => exact False.elim (missing val h')

def iterate (pass : St → Option Round) : Nat → St → Option Round
  | 0,_ => none
  | n+1,s => do
    let r ← pass s
    let t ← r.back.foldlM pair s
    if t = s then some r else iterate pass n t

theorem iterated {a b : St → Option Round} {n : Nat} (pass : Refines a b) :
    Refines (iterate a n) (settle b n) := by
  induction n with
  | zero => intro _ _ ok; cases ok
  | succ n ih =>
    intro s r ok
    simp only [iterate,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨h,head,x,back,exit⟩ := ok
    simp only [settle,pass head,Option.bind_eq_bind,Option.bind_some,folded back]
    split at exit
    · rename_i eq
      rw [if_pos eq]
      exact exit
    rename_i ne
    rw [if_neg ne]
    exact ih exit

#print axioms roundOf
#print axioms iterated
end Makoto.S1.ValidatorBridge.Flow.Joins
