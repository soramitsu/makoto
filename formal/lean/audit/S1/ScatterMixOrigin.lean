import ScatterMixRun

/-! Provenance of every output cell after folding the exclusive returns.
A later update in the same array cannot hide an earlier update. -/
namespace Makoto.S1.ScatterMix
open Forest (Roots State)
open WideMix (stored)

variable {n dst i j : Nat} {root k stop : Nat → Nat} {sizes : List Nat}
    {s : Frame} {a : Roots} {p : Schema.Program} {x : Int} {v : Value}

def output (n : Nat) (root k : Nat → Nat) (grant : Bool) (a : Roots) (x : Int) : Roots :=
  if grant then effect root k x (donor root k a) (List.range n) a else a

def Origin (n : Nat) (root k : Nat → Nat) (grant : Bool) (a : Roots) (x : Int) (final : Roots) :=
  (grant → ∀ j < n, j ≠ 0 →
    (final (root j))[k j]? = if j = 1 then some (.num .u8 x) else (a (root 0))[k 0]?) ∧
  (∀ r d, (∀ j < n, grant → j ≠ 0 → root j = r → k j ≠ d) → (final r)[d]? = (a r)[d]?)

theorem effect_off {r d : Nat} (js : List Nat)
    (miss : ∀ j ∈ js, j ≠ 0 → root j = r → k j ≠ d) :
    (effect root k x v js a r)[d]? = (a r)[d]? := by
  induction js generalizing a with
  | nil => rfl
  | cons j js ih =>
    rw [effect,ih (fun _ m => miss _ (List.mem_cons_of_mem _ m)),update]
    split
    · rename_i same
      exact List.getElem?_set_ne (miss j List.mem_cons_self same.1 same.2.symm)
    rfl

theorem effect_hit (ok : Layout n root dst k stop sizes)
    (js : List Nat) (inside : ∀ j ∈ js, j < n) (unique : js.Nodup)
    (len : (a (root i)).length = Forest.size sizes (root i)) (mem : i ∈ js) (ex : i ≠ 0) :
    (effect root k x v js a (root i))[k i]? = some (stored x v i) := by
  induction js generalizing a with
  | nil => contradiction
  | cons j js ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp unique
    have lt := inside i mem
    rw [effect]
    rcases List.mem_cons.mp mem with rfl | m
    · have lo := (ok.room _ lt).1
      have hi := (ok.room _ lt).2
      rw [effect_off js,update,if_pos ⟨ex,rfl⟩]
      · exact List.getElem?_set_self (by omega)
      intro u h _ same
      have lu := inside _ (List.mem_cons_of_mem _ h)
      have sep := ok.apart u lu _ lt (fun eq => miss (eq ▸ h)) same
      have := (ok.room _ lu).1
      omega
    apply ih (fun _ h => inside _ (List.mem_cons_of_mem _ h)) tail _ m
    simp [update,apply_ite List.length,len]

theorem origin (ok : Layout n root dst k stop sizes)
    (base : State sizes s a) (grant : Bool) (x : Int) :
    Origin n root k grant a x (output n root k grant a x) := by
  cases grant
  · simp [Origin,output]
  constructor
  · intro _ j lt ex
    have hit := effect_hit (x := x) (v := donor root k a) ok (List.range n)
      (fun _ => List.mem_range.mp) List.nodup_range
      (base.len _ (ok.bound j lt)) (List.mem_range.mpr lt) ex
    simp [output,hit,stored,apply_ite some,(ok.donor_ok base).2.1]
  intro r d miss
  exact effect_off _ (fun _ h => miss _ (List.mem_range.mp h) rfl)

end Makoto.S1.ScatterMix
