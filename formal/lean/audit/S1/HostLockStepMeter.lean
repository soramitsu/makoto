import HostLockRestores

/-! Count local continuation work between paid transitions. A
    pre-lock switch uses the waiting bit. A loop head pays for the
    body block and its continuation. Saved callers stay in the sum. -/
namespace Makoto.S1.Cooperative.Network.Registry.Fuel
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {C : Type}

def weight : Raw.Cont C → Nat
  | .block _ => 1
  | .loop _ .top _ => 1
  | .loop _ .head _ => 4
  | .loop _ .body _ => 2

def frame (f : Raw.Frame C) := (f.stack.map weight).sum + (!f.waited).toNat
def frames (fs : List (Raw.Frame C)) := (fs.map frame).sum
def meter (cfg : Raw.Config C) := frame cfg.live + frames cfg.saved

theorem unwind {leave : Bool} {d : Nat} {k out : Raw.Spine C}
    (ok : Raw.unwind leave d k = .ok out) :
    (out.map weight).sum ≤ (k.map weight).sum := by
  obtain ⟨pre,x,ph,f,after,rfl,_,_,rfl⟩ := Raw.target ok
  cases ph <;> cases leave <;> simp [weight] <;> omega

theorem action (cur : Raw.Cursor C) (b : Raw.Budget) (s : Raw.Config C) (op : Raw.Op) :
    meter (Raw.act cur b s op).state ≤ meter s + 2 ∧
    (Raw.act cur b s op).state.ticks = s.ticks := by
  cases op with
  | jump d leave =>
    unfold Raw.act
    cases h : Raw.unwind leave d s.live.stack with
    | error => simp [h]
    | ok k =>
      have bound := unwind h
      simp [h,Raw.moving,Raw.Config.set,meter,frame]
      omega
  | ret =>
    unfold Raw.act
    cases h : s.saved with
    | nil => simp
    | cons f fs => simp [meter,frames,h]; omega
  | call i lock fold body =>
    simp only [Raw.act]
    split <;> simp [meter,Raw.start,frames,frame,weight] <;> omega
  | _ => simp [Raw.act,Raw.stop,Raw.moving,Raw.Config.set,meter,frame,weight] <;> omega

theorem waiting (p : Program) (stmt : Stmt) (lock : Raw.locking stmt = true) :
    Network.decode p stmt = .enterLock := by
  cases stmt with
  | mk k i sp => cases k <;> first | rfl | contradiction

def Bound (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget) (cfg : Raw.Config C)
    (e : Raw.Event C) : Prop :=
  cfg.ticks ≤ e.state.ticks ∧ e.state.ticks ≤ b.steps ∧ e.state.ticks ≤ cfg.ticks+1 ∧
  (e.status = .returned ∨ (∃ i, Network.command cur p cfg = .spawn i) →
    e.state.ticks = cfg.ticks+1) ∧
  meter e.state + 1 ≤ meter cfg + 6*(e.state.ticks - cfg.ticks)

variable (cur : Raw.Cursor C) (p : Program) (b : Raw.Budget)
    (a : Raw.Advice) (cfg : Raw.Config C)

theorem fetched (c : C) (k : Raw.Spine C) (pos : cfg.live.stack = .block c :: k)
    (choice : Option (Stmt × C)) (found : cur.fetch c = choice)
    (live : ∀ why, (Raw.fetch cur p b a cfg k choice).status ≠ .abort why)
    (within : cfg.ticks ≤ b.steps) :
    Bound cur p b cfg (Raw.fetch cur p b a cfg k choice) := by
  cases choice with
  | none =>
    simp [Bound,Raw.fetch,Network.command,found,pos,Raw.moving,Raw.Config.set,
      meter,frame,weight,within]
    omega
  | some pair =>
    obtain ⟨stmt,next⟩ := pair
    simp only [Raw.fetch] at live ⊢
    split
    · rename_i wait
      simp at wait
      have lock := waiting p stmt wait.1.1
      simp [Bound,Network.command,found,pos,lock,meter,frame,wait.1.2,within]
      omega
    · rename_i go
      rw [if_neg go] at live
      split
      · rename_i past
        rw [if_pos past] at live
        exact (live .steps rfl).elim
      · rename_i paid
        let t : Raw.Config C := {cfg with live :=
          {cfg.live with stack := .block next :: k, waited := false}, ticks := cfg.ticks+1}
        obtain ⟨limit,ticks⟩ := action cur b t (Raw.plan p a stmt)
        have before : meter t ≤ meter cfg + 1 := by
          simp [meter,frame,t,pos,weight]
          omega
        change ¬cfg.ticks+1 > b.steps at paid
        change Bound cur p b cfg (Raw.act cur b t (Raw.plan p a stmt))
        have inc : t.ticks = cfg.ticks+1 := rfl
        unfold Bound
        refine ⟨by omega,by omega,by omega,fun _ => ticks.trans inc,by omega⟩

theorem dispatch (stack : Raw.Spine C) (pos : cfg.live.stack = stack)
    (live : ∀ why, (Raw.dispatch cur p b a cfg stack).status ≠ .abort why)
    (within : cfg.ticks ≤ b.steps) :
    Bound cur p b cfg (Raw.dispatch cur p b a cfg stack) := by
  cases stack with
  | nil => exact (live .missingReturn rfl).elim
  | cons hd k =>
    cases hd with
    | block c => exact fetched cur p b a cfg c k pos _ rfl live within
    | loop l ph first =>
      cases ph <;> simp only [Raw.dispatch,Raw.phaseStep] at live ⊢
      · split
        · rename_i past
          rw [if_pos past] at live
          exact (live .steps rfl).elim
        · simp [Bound,Network.command,Raw.moving,Raw.Config.set,meter,frame,weight,pos]
          omega
      · split
        · rename_i failed
          rw [if_pos failed] at live
          exact (live .leaf rfl).elim
        · split <;>
            simp [Bound,Network.command,Raw.moving,Raw.Config.set,meter,frame,weight,pos,within] <;>
            omega
      · simp [Bound,Network.command,Raw.moving,Raw.Config.set,meter,frame,weight,pos,within]
        omega

theorem estimate {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {a : Raw.Advice} {cfg : Raw.Config C} {e : Raw.Event C}
    (ran : Raw.step cur p b a cfg = e) (live : ∀ why, e.status ≠ .abort why)
    (within : cfg.ticks ≤ b.steps) :
    cfg.ticks ≤ e.state.ticks ∧ e.state.ticks ≤ b.steps ∧ e.state.ticks ≤ cfg.ticks+1 ∧
    (e.status = .returned ∨ (∃ i, Network.command cur p cfg = .spawn i) →
      e.state.ticks = cfg.ticks+1) ∧
    meter e.state + 1 ≤ meter cfg + 6*(e.state.ticks - cfg.ticks) := by
  subst e
  exact dispatch cur p b a cfg cfg.live.stack rfl live within

#print axioms unwind
#print axioms action
#print axioms waiting
#print axioms fetched
#print axioms dispatch
#print axioms estimate
end Makoto.S1.Cooperative.Network.Registry.Fuel
