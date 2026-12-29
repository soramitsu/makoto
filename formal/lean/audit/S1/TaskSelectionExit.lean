import TaskChoiceReady

/-! Extend the continuing selection to cover main returns, ordinary
    faults and a failed lock callback. The two abstract premises,
    for host replies and lock results, remain separate from execution. -/
namespace Makoto.S1.Tasks.Selection.Terminal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {Q V F : Type} {m : Machine Q V F} {r u : Pool Q V} {i tag : Nat}
    {a : Action Q V F} {out : State Q V F}

inductive Response (V F : Type) where
  | normal (c : Choice V)
  | failed (o : Oracle) (why : F)

def Licit (r : Pool Q V) : Response V F → Action Q V F → Prop
  | .normal c, act => Admitted r c act
  | .failed o why, .withLock j t call =>
      ∃ old, r.cells.read j = some ⟨.mutex,t,old⟩ ∧ call.body old o (.error why)
  | .failed .., _ => False

def stop (i : TaskId) : Action Q V F → Option (State Q V F)
  | .ret v => if i = mainId then some (.exit v) else none
  | .fault why => some (.fault why)
  | _ => none

variable [DecidableEq V] {resp : Response V F}

def applyAt (m : Machine Q V F) (r : Pool Q V) (i tag : Nat) :
    Response V F → Action Q V F → Option (State Q V F)
  | .normal c, act =>
      match next m r i tag c act with
      | some v => some (.running v)
      | none => stop i act
  | .failed _ why, .withLock j t _ => (readCell r j .mutex t).map (fun _ => .fault why)
  | .failed .., _ => none

theorem stopped (h : stop i a = some out) : Fire m r i tag a out := by
  cases a <;> try contradiction
  · cases h; exact .fault
  · rw [stop] at h
    split at h <;> try contradiction
    cases h
    exact .exit (by assumption)

theorem sound (ok : Licit r resp a) (hit : applyAt m r i tag resp a = some out) :
    Fire m r i tag a out := by
  cases resp with
  | normal c =>
    rw [applyAt] at hit
    cases move : next m r i tag c a with
    | none => rw [move] at hit; exact stopped hit
    | some v => rw [move] at hit; cases hit; exact fires ok move
  | failed o why =>
    cases a <;> try contradiction
    obtain ⟨old,read,body⟩ := ok
    rw [applyAt,readCell_iff.mpr read] at hit
    cases hit
    exact .lockFault read body

theorem emitted (go : Fire m r i tag a out) :
    ∃ resp, Licit r resp a ∧ applyAt m r i tag resp a = some out := by
  cases out with
  | running v =>
    obtain ⟨c,ok,hit⟩ := complete go
    exact ⟨.normal c,ok,by rw [applyAt,hit]⟩
  | exit v =>
    cases go with
    | exit entry => exact ⟨.normal {},trivial,by simp [applyAt,next,entry,stop]⟩
  | fault why =>
    cases go with
    | fault => exact ⟨.normal {},trivial,rfl⟩
    | @lockFault j t call old oracle f found body =>
      exact ⟨.failed oracle why,⟨old,found,body⟩,by rw [applyAt,readCell_iff.mpr found]; rfl⟩

#print axioms stopped
#print axioms sound
#print axioms emitted

end Makoto.S1.Tasks.Selection.Terminal
