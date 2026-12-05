import audit.NativeProof.BinderSource

namespace NativeProof.BinderScope

/-- Reflect the printer's vector with the most recent entry first. Preferred
and fallback names share one namespace, so either may already be active. -/
abbrev Scope (Name : Type) := List (Nat × Name)

def choose [DecidableEq Name] (active : List Name) (fallback : Nat → Name) :
    Nat → Nat → Name → Option (Name × Nat)
  | 0, _, _ => none
  | fuel+1, next, candidate =>
    if candidate ∈ active then
      if recheckFallback then choose active fallback fuel (next+1) (fallback next)
      else some (fallback next, next+1)
    else some (candidate, next)

theorem chosen_fresh [DecidableEq Name] (active : List Name) (fallback : Nat → Name)
    (fuel next : Nat) (candidate emitted : Name) (after : Nat)
    (ok : choose active fallback fuel next candidate = some (emitted, after)) :
    emitted ∉ active := by
  induction fuel generalizing next candidate with
  | zero => simp [choose] at ok
  | succ fuel ih =>
    by_cases occupied : candidate ∈ active
    · exact ih _ _ (by simpa [choose, occupied, recheckFallback] using ok)
    · simp [choose, occupied] at ok
      exact ok.1 ▸ occupied

def byId : Scope Name → Nat → Option Name
  | [], _ => none
  | (i, n) :: rest, id => if i = id then some n else byId rest id

def byName [DecidableEq Name] : Scope Name → Name → Option Nat
  | [], _ => none
  | (i, n) :: rest, name => if n = name then some i else byName rest name

theorem found_in (s : Scope Name) (id : Nat) (name : Name)
    (found : byId s id = some name) : name ∈ s.map Prod.snd := by
  induction s with
  | nil => simp [byId] at found
  | cons b bs ih =>
    rcases b with ⟨i,n⟩
    by_cases hit : i = id
    · simp [byId, hit] at found
      simp [found]
    · exact List.mem_cons_of_mem _ (ih (by simpa [byId, hit] using found))

theorem printed_reference [DecidableEq Name] (s : Scope Name) (unique : (s.map Prod.snd).Nodup)
    (id : Nat) (name : Name) (printed : byId s id = some name) : byName s name = some id := by
  induction s with
  | nil => simp [byId] at printed
  | cons b bs ih =>
    rcases b with ⟨i,n⟩
    obtain ⟨apart, rest⟩ := List.nodup_cons.mp unique
    by_cases hit : i = id
    · simp [byId, hit] at printed
      simp [byName, hit, printed]
    · have old : byId bs id = some name := by simpa [byId, hit] using printed
      have different : n ≠ name := fun eq => apart (eq ▸ found_in bs id name old)
      simpa [byName, different] using ih rest old

theorem open_preserves [DecidableEq Name] (s : Scope Name) (id : Nat) (unique : (s.map Prod.snd).Nodup)
    (fallback : Nat → Name) (fuel next after : Nat) (wanted name : Name)
    (ok : choose (s.map Prod.snd) fallback fuel next wanted = some (name, after)) :
    (((id, name) :: s).map Prod.snd).Nodup :=
  List.nodup_cons.mpr ⟨chosen_fresh _ _ _ _ _ _ _ ok, unique⟩

theorem close_preserves (s : Scope Name) (count : Nat) (unique : (s.map Prod.snd).Nodup) :
    ((s.drop count).map Prod.snd).Nodup := by
  rw [List.map_drop]
  exact unique.drop

end NativeProof.BinderScope
