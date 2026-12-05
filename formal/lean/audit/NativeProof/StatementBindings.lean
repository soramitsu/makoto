import audit.NativeProof.StatementPrinter
import Std.Data.String.ToNat
import Init.Data.List.Erase

namespace NativeProof.StatementBindings
open StatementPrinter

private abbrev Scope := List (Nat × String)
private def generated (n : Nat) := "z" ++ toString n

private theorem distinct (i j : Nat) (eq : generated i = generated j) : i = j :=
  Nat.repr_injective ((String.append_right_inj "z").mp eq)

def Occupied (active : List (Nat × String)) (s : String) := s ∈ active.map Prod.snd

private theorem collision (active : Scope) (s : String) :
    active.any (fun p => p.2 == s) = true ↔ Occupied active s := by
  simp only [List.any_eq_true, beq_iff_eq, Occupied, List.mem_map]

/-- If all indices in an interval are in the stack, the stack has at least
that many entries. Equal source IDs and repeated active names are allowed. -/
private theorem count_generated (n start : Nat) (names : List String)
    (all : ∀ i, start ≤ i → i < start+n → generated i ∈ names) : n ≤ names.length := by
  induction n generalizing start names with
  | zero => omega
  | succ n ih =>
    have first := all start (by omega) (by omega)
    have rest := ih (start+1) (names.erase (generated start)) fun i lo hi => by
      apply (List.mem_erase_of_ne (fun h => (by omega : i ≠ start) (distinct i start h))).mpr
      exact all i (by omega) (by omega)
    rw [List.length_erase_of_mem first] at rest
    have positive := List.length_pos_of_mem first
    omega

private theorem occupied_on_exhaustion (n start : Nat) (active : Scope)
    (fail : fresh active (generated start) (start+1) n = none) :
    ∀ i, start ≤ i → i < start+n → Occupied active (generated i) := by
  induction n generalizing start with
  | zero => omega
  | succ n ih =>
    rw [fresh] at fail
    split at fail
    next hit =>
      intro i lo hi
      by_cases eq : i = start
      · exact eq ▸ (collision _ _).mp hit
      · exact ih (start+1) fail i (by omega) (by omega)
    next => cases fail

/-- The printer's actual search budget always suffices, even when the preferred
name equals a fallback name or the active stack contains duplicate spellings. -/
theorem fresh_total (active : List (Nat × String)) (wanted : String) (next : Nat) :
    ∃ name after, fresh active wanted next (active.length+2) = some (name,after) := by
  cases h : fresh active wanted next (active.length+2) with
  | some p => exact ⟨p.1,p.2,rfl⟩
  | none =>
    rw [fresh] at h
    split at h
    next =>
      have all := occupied_on_exhaustion (active.length+1) next active h
      have count := count_generated (active.length+1) next (active.map Prod.snd) all
      simp only [List.length_map] at count
      omega
    next => cases h

/-- Either the preferred name succeeds immediately, or every fallback index
strictly before the returned one was occupied. Only collisions advance the counter. -/
def FirstAvailable (active : List (Nat × String)) (wanted : String) (next : Nat)
    (name : String) (after : Nat) : Prop :=
  ¬ Occupied active name ∧
    ((name = wanted ∧ after = next) ∨
      (Occupied active wanted ∧ ∃ i, next ≤ i ∧ name = "z" ++ toString i ∧ after = i+1 ∧
        ∀ j, next ≤ j → j < i → Occupied active ("z" ++ toString j)))

theorem fresh_first (active : List (Nat × String)) (wanted : String) (next fuel : Nat)
    (name : String) (after : Nat) (ok : fresh active wanted next fuel = some (name,after)) :
    FirstAvailable active wanted next name after := by
  induction fuel generalizing wanted next with
  | zero => cases ok
  | succ n ih =>
    rw [fresh] at ok
    split at ok
    next hit =>
      obtain ⟨free, immediate | later⟩ := ih _ _ ok
      · obtain ⟨nameEq,countEq⟩ := immediate
        exact ⟨free,Or.inr ⟨(collision _ _).mp hit,next,Nat.le_refl _,nameEq,countEq,by omega⟩⟩
      · obtain ⟨occupied,i,lo,eqName,eqCounter,skipped⟩ := later
        refine ⟨free,Or.inr ⟨(collision _ _).mp hit,i,by omega,eqName,eqCounter,?_⟩⟩
        intro j hj lt
        by_cases eq : j = next
        · exact eq ▸ occupied
        · exact skipped j (by omega) lt
    next free =>
      cases ok
      exact ⟨fun hit => free ((collision _ _).mpr hit), Or.inl ⟨rfl,rfl⟩⟩

/-- Resolution uses the innermost matching ID. Different IDs keep their
prior resolution even when a source nested binder reuses a preferred spelling. -/
theorem resolve_push (b : Nat × String) (scope : List (Nat × String)) (id : Nat) :
    resolve (b :: scope) id = if b.1 = id then some b else resolve scope id := by
  by_cases same : b.1 = id <;> simp [resolve,same]

def NamesAgree (scope : List (Nat × String)) := ∀ id b, resolve scope id = some b →
  scope.find? (fun a => a.2 == b.2) = some b

theorem empty_agrees : NamesAgree [] := by simp [NamesAgree,resolve]

/-- Every in-scope occurrence still finds the identical binder by its emitted
name when the newly chosen binder is pushed. Includes ID shadowing. -/
theorem push_agrees (scope : List (Nat × String)) (id : Nat) (name : String)
    (agree : NamesAgree scope) (freshName : ¬ Occupied scope name) :
    NamesAgree ((id,name) :: scope) := by
  intro q b resolved
  rw [resolve_push] at resolved
  split at resolved
  next =>
    cases resolved
    simp
  next =>
    have old := agree q b resolved
    have differs : name ≠ b.2 := by
      intro eq
      apply freshName
      rw [eq]
      exact List.mem_map_of_mem (List.mem_of_find?_eq_some resolved)
    simpa [List.find?_cons,differs] using old

/-- Leaving the lexical scope restores each outer resolution and keeps the
counter values reached by the body. A failed visit propagates its error. -/
theorem withBinder_run (b : Nat × String) (visit : M α) (s : State) :
    (withBinder b visit).run s =
      match visit.run {s with scope := b :: s.scope} with
      | .error e => .error e
      | .ok (v,doneState) => .ok (v,{doneState with scope := s.scope}) := by
  change (visit.run {s with scope := b :: s.scope} >>= _) = _
  cases h : visit.run {s with scope := b :: s.scope} with
  | error e => rfl
  | ok result => cases result; rfl

/-- The three source binder preferences that the statement printer accepts. -/
inductive Preference where
  | fixed (name : String)
  | witness
  | matchLet

def Preference.wire (p : Preference) (id : Nat) : Lean.Json :=
  .arr #[.num ⟨.ofNat id,0⟩, match p with
    | .fixed name => .arr #[.str "Fixed",.str name]
    | .witness => .arr #[.str "Witness"]
    | .matchLet => .arr #[.str "MatchLet"]]

def Preference.wanted (p : Preference) (s : State) := match p with
  | .fixed name => name
  | .witness => "c" ++ toString s.witness
  | .matchLet => "m" ++ toString s.matchLet

def Preference.advance (p : Preference) (s : State) := match p with
  | .fixed _ => s
  | .witness => {s with witness := s.witness+1}
  | .matchLet => {s with matchLet := s.matchLet+1}

/-- Every well-formed preference reaches a successful call of the printer
model's choose operation and keeps exactly its specified counters. -/
theorem choose_first (p : Preference) (id : Nat) (s : State) :
    ∃ name after, FirstAvailable s.scope (p.wanted s) s.nextZ name after ∧
      (choose (p.wire id)).run s = .ok ((id,name),{p.advance s with nextZ := after}) := by
  obtain ⟨name,after,ok⟩ := fresh_total s.scope (p.wanted s) s.nextZ
  refine ⟨name,after,fresh_first _ _ _ _ _ _ ok,?_⟩
  cases p <;> (conv => lhs; whnf)
  all_goals
    dsimp only [Preference.wanted] at ok
    dsimp only
    rw [ok]
    rfl

/-- Model the choose and push performed by declaration and local binders.
Every resolved occurrence can be looked up by its printed spelling. Closing
the scope with withBinder_run then restores the original resolving stack. -/
theorem choose_capture_free (p : Preference) (id : Nat) (s : State) (agree : NamesAgree s.scope) :
    ∃ name after, (choose (p.wire id)).run s = .ok ((id,name),{p.advance s with nextZ := after}) ∧
      FirstAvailable s.scope (p.wanted s) s.nextZ name after ∧
      NamesAgree ((id,name) :: s.scope) ∧
      resolve ((id,name) :: s.scope) id = some (id,name) ∧
      ∀ q, q ≠ id → resolve ((id,name) :: s.scope) q = resolve s.scope q := by
  obtain ⟨name,after,first,chosen⟩ := choose_first p id s
  refine ⟨name,after,chosen,first,push_agrees _ _ _ agree first.1,by simp [resolve_push],?_⟩
  intro q other
  simp [resolve_push,Ne.symm other]

end NativeProof.StatementBindings
