import RawSimulation

/-! A statement or loop-top tick buys enough administrative transitions
    to finish its bookkeeping. The potential counts all suspended frames.
    Even resuming immediately after every switch cannot undo its decrease. -/
namespace Makoto.S1.Raw
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000
variable {C : Type}

def cost : Cont C → Nat
  | .block _ => 2
  | .loop _ .top _ => 2
  | .loop _ .head _ => 8
  | .loop _ .body _ => 4

def bill (f : Frame C) := (f.stack.map cost).sum + (!f.waited).toNat
def charge (s : Config C) := bill s.live + (s.saved.map bill).sum
def rank (b : Budget) (s : Config C) := 10 * (b.steps - s.ticks) + charge s

def continuing : Status → Bool
  | .running | .switched => true
  | .abort _ | .returned => false

theorem unrollCost {d : Nat} {k t : Spine C} {l : Bool} (ok : unwind l d k = .ok t) :
    (t.map cost).sum ≤ (k.map cost).sum := by
  obtain ⟨pre,x,ph,f,after,rfl,_,_,rfl⟩ := target ok
  cases ph <;> cases l <;> simp [cost] <;> omega

theorem actionCost (cur : Cursor C) (b : Budget) (s : Config C) (op : Op) :
    charge (act cur b s op).state ≤ charge s + 3 ∧ (act cur b s op).state.ticks = s.ticks := by
  cases op with
  | jump d leave =>
    unfold act
    cases h : unwind leave d s.live.stack with
    | error => simp [h]
    | ok k =>
      have := unrollCost h
      simp [h,moving,Config.set,charge,bill]
      omega
  | ret =>
    unfold act
    cases h : s.saved with
    | nil => simp
    | cons f fs => simp [charge,h]; omega
  | call i lock fold body =>
    simp only [act]
    split <;> simp [charge,start,bill,cost] <;> omega
  | _ => simp [act,stop,moving,Config.set,charge,bill,cost] <;> omega

variable (cur : Cursor C) (p : Program) (b : Budget) (a : Advice) (s : Config C)

theorem fetchedCost (c : C) (k : Spine C) (pos : s.live.stack = .block c :: k)
    (choice : Option (Stmt × C)) (go : continuing (fetch cur p b a s k choice).status = true) :
    rank b (fetch cur p b a s k choice).state < rank b s := by
  cases choice with
  | none =>
    simp [fetch,moving,rank,charge,bill,Config.set,pos,cost]
  | some pair =>
    obtain ⟨x,y⟩ := pair
    simp only [fetch] at go ⊢
    split
    · rename_i wait
      simp at wait
      simp [rank,charge,bill,wait.1.2]
    · rename_i no
      rw [if_neg no] at go
      split
      · rename_i past
        simp [past,stop,continuing] at go
      · rename_i paid
        let t : Config C := {s with live := {s.live with stack := .block y :: k, waited := false}, ticks := s.ticks+1}
        obtain ⟨limit,ticks⟩ := actionCost cur b t (plan p a x)
        have before : charge t ≤ charge s + 1 := by
          simp [charge,bill,t,pos,cost]
          omega
        change ¬s.ticks+1 > b.steps at paid
        change rank b (act cur b t (plan p a x)).state < rank b s
        unfold rank
        rw [ticks]
        have inc : t.ticks = s.ticks+1 := rfl
        omega

theorem nextCost (k : Spine C) (pos : s.live.stack = k)
    (go : continuing (dispatch cur p b a s k).status = true) :
    rank b (dispatch cur p b a s k).state < rank b s := by
  cases k with
  | nil => contradiction
  | cons x k =>
    cases x with
    | block c => exact fetchedCost cur p b a s c k pos _ go
    | loop l ph first =>
      cases ph <;> simp only [dispatch,phaseStep] at go ⊢
      · split
        · rename_i bad
          simp [bad,stop,continuing] at go
        · simp [rank,charge,bill,moving,Config.set,pos,cost]
          omega
      · split
        · rename_i bad
          simp [bad,stop,continuing] at go
        · split <;> simp [rank,charge,bill,moving,Config.set,pos,cost] <;> omega
      · simp [rank,charge,bill,moving,Config.set,pos,cost]

theorem decreases (go : continuing (step cur p b a s).status = true) :
    rank b (step cur p b a s).state < rank b s :=
  nextCost cur p b a s s.live.stack rfl go

#print axioms unrollCost
#print axioms actionCost
#print axioms decreases
end Makoto.S1.Raw
