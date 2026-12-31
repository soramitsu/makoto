import HostRegistryEffect

/-! A task switch does not change the allocation cursor. Transfer
    the live stack predicate to the exact output of a transition. -/
namespace Makoto.S1.Cooperative.Network.Registry
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {P Q : Nat → Prop} {c : Codes V}

theorem cursor (s : Pool V) (c : Codes V) : (schedule c s).next = s.next := by
  have recordNext (t : Pool V) (v : Option V) : (record t v).next = t.next := by
    cases v <;> rfl
  unfold schedule
  split
  · rfl
  · split
    · rfl
    · rw [recordNext]

def switchOut (c : Codes V) (s : Pool V) : Pool V :=
  match s.stop with
  | .live => schedule c (save s s.current)
  | _ => s

theorem switchCursor (s : Pool V) (c : Codes V) : (switchOut c s).next = s.next := by
  unfold switchOut
  split
  · rw [cursor]; rfl
  · rfl

theorem switchValid (ok : Valid P s) (live : (switchOut c s).stop = .live) :
    Valid P (switchOut c s) := by
  unfold switchOut at *
  cases h : s.stop <;> rw [h] at live <;> first | exact ok | exact switched ok live

variable [DecidableEq V]

theorem transition (c : Codes V) (s : Pool V) (a : Answer V)
    (op : Op) (status : Raw.Status) (mark : Raw.Mark)
    (ok : Valid P s)
    (live : (transit c s a op status mark).stop = .live)
    (old : ∀ i, (status = .returned → i ≠ s.current.id) → i < s.next → P i → Q i)
    (birth : ∀ fid, op = .spawn fid → (transit c s a op status mark).next ≠ s.next → Q s.next) :
    Valid Q (transit c s a op status mark) := by
  cases status with
  | abort => contradiction
  | returned => exact finished ok a.value live (fun i ne => old i (fun _ => ne))
  | running => exact localEffect ok c a op (fun i => old i (by simp)) birth
  | switched =>
    let t := match mark with
      | .wait => s
      | .ret => unlock s a.value
      | _ => effect c s a op
    change (switchOut c t).stop = .live at live
    change ∀ fid, op = .spawn fid → (switchOut c t).next ≠ s.next → Q s.next at birth
    rw [switchCursor] at birth
    apply switchValid _ live
    have send : ∀ i, i < s.next → P i → Q i := fun i => old i (by simp)
    have keep : Valid Q s := ⟨ok.1,lift ok.2 (Nat.le_refl _) (fun i _ => send i)⟩
    unfold t at birth ⊢
    cases mark with
    | wait => exact keep
    | ret => exact unlocked keep _
    | _ => exact localEffect ok c a op send birth

#print axioms cursor
#print axioms switchCursor
#print axioms switchValid
#print axioms transition
end Makoto.S1.Cooperative.Network.Registry
