import HostReapMachine

/-! Every recorded result is a payload on a previously allocated slot. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Reaping
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

def Shape (_ : Nat) : Tasks.Thread (Job C V) (Response V) → Prop
  | .live tag _ => tag = 0
  | .done tag msg => tag = 0 ∧ ∃ v, msg = .inr v

def Sized (t : Table C V) := t.tasks.Valid Shape

theorem startSized (q : Raw.Config C) : Sized (first q : Table C V) :=
  (Tasks.Table.valid_empty _).push rfl

variable {i : Nat} {r : Signal V}

theorem informed (ok : Sized t) (seen : t.tasks.read i = some (.live 0 ⟨y,none⟩)) :
    Sized (told t i y r) := ok.replace seen rfl

theorem smaller (ok : Sized t) (i : Nat) : Sized (erase t i) := ok.erase i

variable [DecidableEq V] {m : Model C V} {v : V}

theorem stepSized (ok : Sized t) (seen : t.tasks.read i = some (.live 0 ⟨y,some r⟩))
    (move : Tasks.Fire m t i 0 (enact cur p op v e) (.running u)) : Sized u := by
  cases status : e.status with
  | abort =>
    simp only [enact,status] at move
    cases move
  | returned =>
    simp only [enact,status] at move
    cases move
    exact ok.replace seen ⟨rfl,v,rfl⟩
  | running | switched =>
    rw [advances (by simp [status])] at move
    cases op with
    | spawn =>
      simp only [resumeOrSpawn] at move
      split at move
      · cases move
      cases move
      · exact ok.replace seen rfl
      · apply Tasks.Table.Valid.push
        · exact ok.replace seen rfl
        · rfl
    | _ =>
      simp only [resumeOrSpawn] at move
      cases move
      exact ok.replace seen rfl

#print axioms startSized
#print axioms informed
#print axioms smaller
#print axioms stepSized
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Reaping
