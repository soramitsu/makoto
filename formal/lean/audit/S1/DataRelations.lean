import DataInvariant

/-! Universal obligations for a relation on dynamic data. The control
action is determined by the actual instruction and the data response.
Faults are explicit, including host failures that leave no next store.
The response relation need not be finite, deterministic or computable. -/
namespace Makoto.S1.Raw.Relational
open Schema
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

abbrev PC := Config Window
variable {D : Type}
abbrev Region (D : Type) := PC → D → Prop
abbrev Replies (D : Type) := PC → D → Option (Advice × D) → Prop

variable (p : Program) (b : Budget) (r : Replies D)

def valid (I Q : Region D) (c : PC) (_s : D) (x : Option (Advice × D)) : Prop :=
  match x with
  | none => False
  | some (a,t) =>
    let e := step machine p b a c
    if continuing e.status then I e.state t else e.status = Status.returned ∧ Q e.state t

def Rule (I Q : Region D) :=
  ∀ c s, I c s → (∃ x, r c s x) ∧ ∀ x, r c s x → valid p b I Q c s x

/-- A cut records only transitions that can be resumed. -/
inductive Cut : PC → D → List Advice → PC → D → Prop where
  | empty (c s) : Cut c s [] c s
  | next {c s xs z u a t} (reply : r c s (some (a,t)))
      (go : continuing (step machine p b a c).status = true)
      (rest : Cut (step machine p b a c).state t xs z u) : Cut c s (a::xs) z u

def Safe (Q : Region D) (c : PC) (s : D) :=
  ∀ xs z t, Cut p b r c s xs z t →
    (∃ x, r z t x) ∧ ∀ x, r z t x → valid p b (fun _ _ => True) Q z t x

def Done (Q : Region D) (c : PC) (s : D) (xs : List Advice) :=
  ∃ ys z t a u, xs = ys ++ [a] ∧ Cut p b r c s ys z t ∧ r z t (some (a,u)) ∧
    (step machine p b a z).status = .returned ∧ Q (step machine p b a z).state u

variable {p b r} {c z : PC} {s t : D} {xs : List Advice} {I Q : Region D}

theorem invariant (ok : Rule p b r I Q) (start : I c s)
    (path : Cut p b r c s xs z t) : I z t := by
  induction path with
  | empty => exact start
  | next reply go _ ih =>
    have v := (ok _ _ start).2 _ reply
    simp only [valid,go,if_true] at v
    exact ih v

theorem projectsCut (path : Cut p b r c s xs z t) :
    run machine p b c xs = (.running,z) ∧
    run source p b (erase machine c) xs = (.running,erase machine z) ∧
    xs.length + rank b z ≤ rank b c := by
  have done : run machine p b c xs = (.running,z) := by
    induction path with
    | empty => rfl
    | next _ go _ ih => simp only [run,go,if_true,ih]
  refine ⟨done,?_,?_⟩
  · rw [← projects,done]; rfl
  · have h := bound machine p b c xs (by rw [done]; rfl)
    rw [done] at h
    exact h

theorem sound (ok : Rule p b r I Q) (start : I c s) : Safe p b r Q c s := by
  intro xs z t cut
  obtain ⟨enabled,all⟩ := ok _ _ (invariant ok start cut)
  refine ⟨enabled,fun x hit => ?_⟩
  have v := all x hit
  cases x with
  | none => contradiction
  | some pair =>
    obtain ⟨a,u⟩ := pair
    simp only [valid] at v ⊢
    split <;> rename_i status
    · trivial
    · rw [if_neg status] at v; exact v

theorem complete (safe : Safe p b r Q c s) : ∃ I, I c s ∧ Rule p b r I Q := by
  let I : Region D := fun z t => ∃ xs, Cut p b r c s xs z t
  refine ⟨I,⟨[],.empty ..⟩,?_⟩
  intro z t reached
  obtain ⟨xs,path⟩ := reached
  obtain ⟨enabled,all⟩ := safe xs z t path
  refine ⟨enabled,?_⟩
  intro x hit
  have v := all x hit
  cases x with
  | none => contradiction
  | some pair =>
    obtain ⟨a,u⟩ := pair
    simp only [valid] at v ⊢
    split <;> rename_i test
    · refine ⟨xs ++ [a],?_⟩
      clear v enabled all safe
      induction path with
      | empty => exact .next hit test (.empty ..)
      | next reply go later ih => exact .next reply go (ih hit test)
    · rw [if_neg test] at v; exact v

theorem total (ok : Rule p b r I Q) (start : I c s) :
    ∃ xs, Done p b r Q c s xs := by
  suffices h : ∀ n, rank b c < n → ∃ xs, Done p b r Q c s xs from h _ (Nat.lt_succ_self _)
  intro n
  induction n generalizing c s with
  | zero => omega
  | succ n ih =>
    intro le
    obtain ⟨⟨x,hit⟩,all⟩ := ok c s start
    have v := all x hit
    cases x with
    | none => contradiction
    | some pair =>
      obtain ⟨a,u⟩ := pair
      simp only [valid] at v
      split at v <;> rename_i go
      · have progress := decreases machine p b a c go
        obtain ⟨_,ys,z,t,x,w,rfl,path,reply,ret,post⟩ := ih v (by omega)
        exact ⟨_,a::ys,z,t,x,w,rfl,.next hit go path,reply,ret,post⟩
      · exact ⟨[a],[],c,s,a,u,rfl,.empty ..,hit,v⟩

theorem result (done : Done p b r Q c s xs) :
    (run machine p b c xs).1 = .returned ∧
    run source p b (erase machine c) xs =
      (.returned,erase machine (run machine p b c xs).2) ∧
    xs.length ≤ rank b c + 1 ∧ ∃ u, Q (run machine p b c xs).2 u := by
  obtain ⟨ys,z,t,a,u,rfl,path,_,ret,post⟩ := done
  obtain ⟨ran,_,len⟩ := projectsCut path
  rw [← projects,splice,ran]
  simp only [continuing,run,ret,if_true,finalView,List.length_append,List.length_cons,List.length_nil]
  exact ⟨rfl,rfl,by omega,u,post⟩

theorem forBytes {bytes : List UInt8} {fid : Nat} (read : decode bytes = some p)
    (first : beginAt machine p fid = some c) (depth : 0 < b.depth)
    (ok : Rule p b r I Q) (start : I c s) :
    (∀ q, Represents bytes q ↔ q = p) ∧ beginAt source p fid = some (erase machine c) ∧
    0 < b.depth ∧ Safe p b r Q c s ∧
    ∀ ys y u, Cut p b r c s ys y u → I y u ∧
      run source p b (erase machine c) ys = (.running,erase machine y) ∧
      (∃ rest, Done p b r Q y u rest) ∧
      ∀ rest, Done p b r Q y u rest →
        (run machine p b c (ys ++ rest)).1 = .returned ∧
        run source p b (erase machine c) (ys ++ rest) =
          (.returned,erase machine (run machine p b c (ys ++ rest)).2) ∧
        (ys ++ rest).length ≤ rank b c + 1 ∧
        ∃ v, Q (run machine p b c (ys ++ rest)).2 v := by
  refine ⟨unique read,?_,depth,sound ok start,?_⟩
  · rw [← initial machine,first]; rfl
  intro ys y u path
  obtain ⟨seen,view,bound⟩ := projectsCut path
  have active := invariant ok start path
  refine ⟨active,view,total ok active,?_⟩
  intro rest done
  obtain ⟨ended,projected,limit,v,post⟩ := result done
  rw [splice,seen,splice,view]
  simp only [continuing,if_true,List.length_append]
  exact ⟨ended,projected,by omega,v,post⟩

/-- No vacuous or optimistic interpretation of a primitive. -/
theorem reject (start : I c s) (bad : (∀ x, ¬ r c s x) ∨ r c s none) :
    ¬ Rule p b r I Q := by
  intro ok
  obtain ⟨⟨x,h⟩,all⟩ := ok c s start
  rcases bad with dead | fault
  · exact dead x h
  · exact all none fault

abbrev Local := Data.Store × Option Data.Value

def eval (p : Program) (f : Func) : Replies Local := fun pc s x =>
  x = match Data.effect f s.1 pc.live.stack with
    | .error _ => none
    | .ok d => if Data.typed p f d.data then some (Data.answer d,d.data,d.result) else none

def inside (I : Data.Invariant.Region) : Region Local :=
  fun pc st => st.2 = none ∧ I pc st.1

def final (p : Program) (f : Func) (Q : Data.Invariant.Post) : Region Local :=
  fun _ st => ∃ v, st.2 = some v ∧ Data.closed p f st.1 v ∧ Q v st.1

/-- The deterministic data interpreter implements this interface. It
does not delegate any decision to a nondeterministic control policy. -/
theorem concrete {f : Func} {L : Data.Invariant.Region} {Post : Data.Invariant.Post}
    (rule : Data.Invariant.Rule p f b L Post) :
    Rule p b (eval p f) (inside L) (final p f Post) := by
  intro pc s h
  obtain ⟨d,effect,types,dispatch⟩ := rule _ _ h.2
  have eq : ∀ x, eval p f pc s x ↔ x = some (Data.answer d,d.data,d.result) := by
    intro x
    simp only [eval,effect,types,if_true]
  refine ⟨⟨_,(eq _).mpr rfl⟩,?_⟩
  intro x hit
  rw [(eq x).mp hit]
  dsimp only at dispatch
  rcases dispatch with ⟨go,empty,next⟩ | ⟨done,v,value,endAt,post⟩
  · simp only [valid,go,continuing,if_true,inside,empty,next,and_self]
  · simp only [valid,done,continuing,Bool.false_eq_true,if_false]
    exact ⟨True.intro,v,value,endAt,post⟩

#print axioms invariant
#print axioms projectsCut
#print axioms sound
#print axioms complete
#print axioms total
#print axioms result
#print axioms forBytes
#print axioms reject
#print axioms concrete

end Makoto.S1.Raw.Relational
