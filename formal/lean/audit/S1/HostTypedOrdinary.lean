import CooperativeCore
import DataCallRun

/-! The local interpreter accepts calls with bodies, heap operations and
    console input and output. None of them dispatches a scheduler service,
    regardless of the validity of other declarations in the program. -/
namespace Makoto.S1.Cooperative.Network.Typed
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C : Type} {cur : Cursor C} {p : Program} {f : Func}
    {cfg : Config C} {s : Calls.State} {d : Calls.Change}

private theorem localCall {dst : Option Nat} {i : Nat} {args : List Arg}
    {ghosts : List Spec} {site : Nat} {span : Span}
    (ok : Calls.reach p s dst i args ghosts = .ok d) :
    Network.decode p ⟨.Call dst (.Fn i) args ghosts,site,span⟩ = .ordinary := by
  simp only [Calls.reach,bindOk,mustOk] at ok
  obtain ⟨g,found,ok⟩ := ok
  simp only [Network.decode,found]
  cases body : g.body with
  | some => rfl
  | none =>
    cases tag : g.intrinsic with
    | none => rfl
    | some op =>
      cases op <;> try rfl
      all_goals
        have heap : Calls.opOf g = none := by simp only [Calls.opOf,body,tag]
        have output : Calls.output g dst args ghosts = none := by
          unfold Calls.output
          split
          · rfl
          rw [tag]
          simp
        have read : Calls.readTarget g dst args ghosts = false := by
          simp [Calls.readTarget,Calls.byteDecl,tag]
        simp only [heap,output,read,Bool.false_eq_true,if_false] at ok
        simp only [Calls.call,bindOk,mustOk,reqOk] at ok
        obtain ⟨g',found',_,sig,_⟩ := ok
        rw [found] at found'
        cases found'
        simp [Calls.signature,body] at sig

private theorem localStatement {x : Stmt} (ok : Calls.perform p s x.kind = .ok d) :
    Network.decode p x = .ordinary := by
  obtain ⟨kind,site,span⟩ := x
  cases kind <;> try rfl
  case Call dst target args ghosts =>
    cases target
    simp only [Calls.perform,bindOk,mustOk,reqOk] at ok
    obtain ⟨_,_,_,_,ok⟩ := ok
    exact localCall ok
  all_goals
    simp only [Calls.perform,bindOk,mustOk,reqOk] at ok
    obtain ⟨_,_,_,_,_,fail,_⟩ := ok
    contradiction

/-- Only the instruction actually fetched must have evaluated successfully.
    Other functions, arms and continuations can contain cooperative effects. -/
theorem ordinary (ok : effectAt cur Calls.engine p f s cfg.live.stack = .ok d) :
    command cur p cfg = .ordinary := by
  unfold command
  cases top : cfg.live.stack with
  | nil => rfl
  | cons k tail =>
    cases k with
    | loop => rfl
    | block code =>
      rw [top] at ok
      simp only [effectAt] at ok
      cases found : cur.fetch code with
      | none => simp [found]
      | some pair =>
        obtain ⟨x,next⟩ := pair
        rw [found] at ok
        simp only [found]
        exact localStatement (x := x) (s := s) (d := d) ok

end Makoto.S1.Cooperative.Network.Typed
