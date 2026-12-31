import HostTypedDetachSite

/-! Execute the checked Option and Result conversion without running
    the worker. Only the successful branch contains a detach. -/
namespace Makoto.S1.Cooperative.Network.Typed.Detach
open Schema HostLive.StaticFlow.CellStep
open Mutex (Start)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (root)
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {V : Type} {p : Schema.Program} {b : Raw.Budget} {codes : Codes V}
    {q u c : Post.Config} {ad : Raw.Advice} {i : Nat}

def Mode.route (m : Mode) : List Nat → Option Mode
  | [] => some m
  | k::ks =>
    if k = 61 then none else
    if k = 60 then if m = .pending then Mode.detached.route ks else none
    else m.route ks

def afterAnswer (v : V) (j : Post.Task) (i : Nat) : Network.Answer V :=
  response v (Post.advice j i) false (if i = 60 then j.getD 0 else 0)

def afterAnswers (v : V) (j : Post.Task) (ops : List Nat) := ops.map (afterAnswer v j)

variable [DecidableEq V] {m n : Mode} {yes : Bool} {ops : List Nat}

theorem routed (x : Context V) (v : V)
    (ok : EchoDetach.check p = true)
    (path : Post.Trace p b (Post.selected yes) ops q u)
    (route : m.route ops = some n) (held : m = .pending → yes = true) :
    run Raw.machine p b codes (x.state c m q) (afterAnswers v (Post.selected yes) ops) =
      x.state c n u := by
  induction path generalizing m with
  | done => cases route; rfl
  | @step q u i ops here _ ran tail ih =>
    simp only [Mode.route] at route
    split at route <;> try contradiction
    rename_i away
    have dec := dispatched ok here away
    have quiet : (Post.advice (Post.selected yes) i).switches = false := by
      unfold Post.advice; split <;> rfl
    simp only [run,afterAnswers,List.map_cons,List.foldl_cons]
    split at route
    · rename_i hit
      split at route <;> try contradiction
      rename_i pending
      have yesEq := held pending
      subst yes m i
      change command Raw.machine p q = .sync .TaskDetach at dec
      rw [show afterAnswer v (Post.selected true) 60 =
        response v (Post.advice (Post.selected true) 60) false 2 from rfl]
      rw [detach x v dec quiet ran]
      exact ih route (fun _ => rfl)
    · rename_i miss
      simp only [At,miss,if_false] at dec
      simp only [afterAnswer,miss,if_false]
      rw [ordinary x m v dec quiet ran]
      exact ih route held

theorem exhausted (x : Context V) (v : V) (ok : EchoDetach.check p = true)
    (path : Post.Path p (Post.selected yes) q u c) (child : Post.Config) :
    let m := result yes
    let j := Post.selected yes
    let bad := tick Raw.machine p root.budget codes (x.state child m u)
      (afterAnswer v j (Post.nextSite j))
    bad.pool = {x.pool m (64+1) with stop := .fault .steps} := by
  have dec := dispatched ok path.blocked (by cases yes <;> decide)
  have ord : command Raw.machine p u = .ordinary := by rw [dec]; cases yes <;> rfl
  have quiet : (afterAnswer v (Post.selected yes) (Post.nextSite (Post.selected yes))).localStep.switches = false := by
    cases yes <;> rfl
  have hit : (Raw.step Raw.machine p root.budget (Post.advice (Post.selected yes)
      (Post.nextSite (Post.selected yes))) u).state.ticks = 65 := by
    have spent := path.spent
    unfold Raw.Full.spent at spent
    split at spent <;> try contradiction
    · rename_i w tail stack
      cases fetch : Raw.machine.fetch w with
      | none => simp [fetch] at spent
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        have safe : (Post.advice (Post.selected yes) (Post.nextSite (Post.selected yes))).moreTasks = false :=
          by cases yes <;> rfl
        simp [Raw.step,Raw.dispatch,stack,Raw.fetch,fetch,safe,path.ticks,root,Raw.stop]
    · rename_i l tail stack
      simp [Raw.step,Raw.dispatch,stack,Raw.phaseStep,path.ticks,root,Raw.stop]
  dsimp only
  rw [active _ _ _ (by rw [ord];rfl) quiet (by simp [ord])]
  simp only [commit,afterAnswer,response,encode,path.rejected,transit,hit]
  rfl

#print axioms routed
#print axioms exhausted
end Makoto.S1.Cooperative.Network.Typed.Detach
