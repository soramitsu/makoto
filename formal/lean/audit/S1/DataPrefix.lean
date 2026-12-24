import DataBridge

/-! Ownership and failure localization for arbitrary prefixes. A local
    effect produces a proposed store. It commits only after the type
    check and control transition succeed. -/
namespace Makoto.S1.Raw.Data.Prefix
open Schema
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

abbrev PC := Config Window
variable (p : Program) (f : Func) (b : Budget)

def Go (c : PC) (s : Store) (d : Change) : Prop :=
  effect f s c.live.stack = .ok d ∧ typed p f d.data = true ∧
  (step machine p b (answer d) c).status = .running ∧ d.result = none

abbrev next (c : PC) (d : Change) := (step machine p b (answer d) c).state

inductive Live : Nat → PC → Store → PC → Store → Prop where
  | here (c : PC) (s : Store) : Live 0 c s c s
  | more {n c s d z t} (go : Go p f b c s d)
      (later : Live n (next p b c d) d.data z t) : Live (n+1) c s z t

def Proposed (s : Store) (d : Change) : Prop :=
  (emitted d.result ++ d.data.inventory).Perm s.inventory ∧
  (emitted d.result ++ d.data.inventory).Nodup ∧ s.retired <:+ d.data.retired

variable {p f b} {c z : PC} {s t : Store} {n : Nat} {d : Change}

theorem tentative (prior : valid p f s t) (ok : effect f t z.live.stack = .ok d) :
    Proposed s d := by
  have perm : (emitted d.result ++ d.data.inventory).Perm t.inventory := by
    apply List.perm_iff_count.mpr
    intro i
    rw [List.count_append,Nat.add_comm]
    exact (effectCount i ok).1
  exact ⟨perm.trans prior.2.1,perm.symm.nodup prior.2.2.1,
    prior.2.2.2.trans (effectCount 0 ok).2⟩

theorem preserved (path : Live p f b n c s z t)
    (shape : typed p f s = true) (distinct : s.inventory.Nodup) :
    valid p f s t ∧ n + rank b z ≤ rank b c ∧
      (∀ change, effect f t z.live.stack = .ok change → Proposed s change) := by
  suffices h : valid p f s t ∧ n + rank b z ≤ rank b c from
    ⟨h.1,h.2,fun _ ok => tentative (z := z) h.1 ok⟩
  induction path with
  | here c s =>
    exact ⟨⟨shape,List.Perm.refl _,distinct,⟨[],rfl⟩⟩,by simp⟩
  | @more n c s d z t go later ih =>
    have first := checkedStep (c := c) go.1 distinct go.2.1 (by simp [go.2.2.2,emitted])
    obtain ⟨rest,bound⟩ := ih first.1 first.2.2.1
    have smaller : rank b (next p b c d) < rank b c :=
      decreases machine p b (answer d) c (by rw [go.2.2.1]; rfl)
    exact ⟨composed first rest,by omega⟩

def Fault (p : Program) (f : Func) (b : Budget) (c : PC) (s : Store) (why : Failure) :=
  match effect f s c.live.stack with
  | .error e => why = e
  | .ok proposal =>
    if typed p f proposal.data then
      match (step machine p b (answer proposal) c).status,proposal.result with
      | .running,none => False
      | .returned,some v => ¬closed p f proposal.data v ∧ why = Failure.invalid
      | _,_ => why = Failure.trapped
    else why = Failure.invalid

def Stops (p : Program) (f : Func) (b : Budget) (fuel : Nat) (c : PC) (s : Store)
    (why : Failure) (i ticks : Nat) :=
  i = site c.live.stack ∧
   ((fuel = 0 ∧ why = .limit ∧ ticks = c.ticks) ∨
    (0 < fuel ∧ ticks = c.ticks + 1 ∧ Fault p f b c s why))

variable {why : Failure} {i ticks : Nat}

theorem locateFailure (bad : drive p f b n c s = .rejected why i ticks) :
    ∃ k z t, k ≤ n ∧ Live p f b k c s z t ∧ Stops p f b (n-k) z t why i ticks := by
  induction n generalizing c s why i ticks with
  | zero =>
    cases bad
    exact ⟨0,c,s,by omega,.here ..,rfl,.inl ⟨rfl,rfl,rfl⟩⟩
  | succ n ih =>
    rw [drive] at bad
    dsimp only at bad
    split at bad
    · rename_i error failure
      cases bad
      exact ⟨0,c,s,by omega,.here ..,rfl,.inr ⟨by omega,rfl,by rw [Fault,failure]⟩⟩
    rename_i d data
    split at bad
    · rename_i shaped
      split at bad
      · rename_i running none
        cases rest : drive p f b n (next p b c d) d.data with
        | success q => unfold next at rest; rw [rest] at bad; contradiction
        | rejected e j m =>
          obtain ⟨k,z,t,bound,path,endAt⟩ := ih rest
          unfold next at rest
          rw [rest] at bad
          cases bad
          refine ⟨k+1,z,t,by omega,.more ⟨data,shaped,running,none⟩ path,?_⟩
          simpa using endAt
      · rename_i v done value
        split at bad <;> try contradiction
        rename_i openAtReturn
        cases bad
        refine ⟨0,c,s,by omega,.here ..,rfl,.inr ⟨by omega,rfl,?_⟩⟩
        simp [Fault,data,shaped,done,value,openAtReturn]
      · cases bad
        refine ⟨0,c,s,by omega,.here ..,rfl,.inr ⟨by omega,rfl,?_⟩⟩
        simp only [Fault,data,shaped,if_true]
    · rename_i mismatch
      cases bad
      exact ⟨0,c,s,by omega,.here ..,rfl,.inr ⟨by omega,rfl,by simp [Fault,data,mismatch]⟩⟩

theorem beforeFailure (shape : typed p f s = true) (distinct : s.inventory.Nodup)
    (bad : drive p f b n c s = .rejected why i ticks) :
    ∃ k z t, k ≤ n ∧ Live p f b k c s z t ∧ Stops p f b (n-k) z t why i ticks ∧
      valid p f s t ∧ k + rank b z ≤ rank b c ∧
      (∀ change, effect f t z.live.stack = .ok change → Proposed s change) := by
  obtain ⟨k,z,t,bound,path,stop⟩ := locateFailure bad
  exact ⟨k,z,t,bound,path,stop,preserved path shape distinct⟩

#print axioms beforeFailure
#print axioms tentative
#print axioms preserved
#print axioms locateFailure
end Makoto.S1.Raw.Data.Prefix
