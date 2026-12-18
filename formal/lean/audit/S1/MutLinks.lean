import MutBindings

/-! Relate the callee's post-state to the returned symbols and then to
the fresh versions of the caller's roots. Mutable formals retain their
original argument indices even when the binder names count only loans. -/
namespace Makoto.S1.Mutable
open Bridge Owned Emit

def outputs (out : State) (v : Int) : State
  | 0 => some v
  | k+1 => out k

def names (site : Nat) (args : List Actual) (dst : Option Nat) : List (Nat × String) :=
  (if dst.isSome then [(0,"cr" ++ toString site)] else []) ++
  (edits args).zipIdx.map fun (e,n) => (e.1+1,"cw" ++ toString site ++ "_" ++ toString n)

def links (args : List Actual) (dst : Option Nat) : List (Nat × Nat) :=
  ((edits args).map fun e => (e.2,e.1+1)) ++ dst.toList.map fun i => (i,0)

-- Use structural recursion so equality to the observed row can be
-- checked by kernel reduction. Each affected root is allocated once.
private def addRoot (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js =>
    if i < j then i :: j :: js else if i = j then j :: js else j :: addRoot i js

private theorem root_mem (i j : Nat) (xs : List Nat) :
    i ∈ addRoot j xs ↔ i = j ∨ i ∈ xs := by
  induction xs with
  | nil => simp [addRoot]
  | cons k ks ih =>
    rw [addRoot]
    split
    · simp
    split
    · subst k
      simp
    · simp only [List.mem_cons,ih]
      exact or_left_comm

def targets (args : List Actual) (dst : Option Nat) :=
  ((links args dst).map Prod.fst).foldr addRoot []

private theorem targets_mem {i : Nat} {args : List Actual} {dst : Option Nat} :
    i ∈ targets args dst ↔ i ∈ (links args dst).map Prod.fst := by
  unfold targets
  induction (links args dst).map Prod.fst with
  | nil => simp
  | cons j js ih => simp only [List.foldr_cons,root_mem,ih,List.mem_cons]

def equation (vars ports : Scope) (link : Nat × Nat) : Option Term := do
  return .eq (← vars link.1) (← ports link.2)

def current (g : Fn) (xs ports : Scope) : Scope := fun k =>
  if k < g.params.length then
    if g.params[k]? = some .RefMut then ports (k+1) else xs k
  else none

def reply (g : Fn) (ports : Scope) := if g.result.isSome then ports 0 else none

variable {f g : Fn} {args : List Actual} {dst : Option Nat} {site i k v' : Nat}
    {s old out : State} {v : Int} {ρ : Env} {p : Cursor} {xs ports : Scope} {n : Nat}

theorem outputs_ready (loans : legal f.mutable g.params args dst = true)
    (returned : post g old out v) :
    ∀ k name, (k,name) ∈ names site args dst → ∃ x, outputs out v k = some x ∧ wf x := by
  intro k name m
  rcases List.mem_append.mp m with result | edit
  · split at result
    · cases List.mem_singleton.mp result
      exact ⟨_,rfl,returned.2.1⟩
    · contradiction
  obtain ⟨⟨⟨j,i⟩,index⟩,mem,eq⟩ := List.mem_map.mp edit
  cases eq
  have hit := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem)
  obtain ⟨x,slot⟩ := Option.isSome_iff_exists.mp (returned.1.live j (edit_ok loans hit).1)
  exact ⟨x,slot,returned.1.safe _ _ slot⟩

theorem link_value (loans : legal f.mutable g.params args dst = true)
    (returned : post g old out v) (m : (i,k) ∈ links args dst) :
    resume args dst s out v i = outputs out v k ∧ (outputs out v k).isSome = true := by
  rcases List.mem_append.mp m with edit | result
  · obtain ⟨⟨j,r⟩,mem,eq⟩ := List.mem_map.mp edit
    cases eq
    exact ⟨writeback_edit loans mem,returned.1.live j (edit_ok loans mem).1⟩
  · obtain ⟨j,mem,eq⟩ := List.mem_map.mp result
    cases eq
    cases dst with
    | none => contradiction
    | some i =>
      cases List.mem_singleton.mp mem
      exact ⟨Owned.result,rfl⟩

theorem targets_live (loans : legal f.mutable g.params args dst = true)
    (returned : post g old out v) :
    ∀ i ∈ targets args dst, (resume args dst s out v i).isSome = true := by
  intro i m
  rw [targets_mem] at m
  obtain ⟨⟨j,k⟩,mem,eq⟩ := List.mem_map.mp m
  cases eq
  obtain ⟨same,live⟩ := link_value (s := s) loans returned mem
  exact same.symm ▸ live

theorem targets_frame (off : i ∉ targets args dst) : s i = resume args dst s out v i := by
  rw [targets_mem] at off
  symm
  apply unchanged_edit
  · rintro rfl
    exact off (List.mem_map.mpr ⟨(i,0),by simp [links],rfl⟩)
  · intro k hit
    exact off (List.mem_map.mpr ⟨(i,k+1),List.mem_append_left _
      (List.mem_map.mpr ⟨(k,i),hit,rfl⟩),rfl⟩)

theorem current_vars (params : Vars xs old ρ) (vals : Vars ports (outputs out v) ρ)
    (returned : post g old out v) : Vars (current g xs ports) out ρ := by
  intro i t hit
  unfold current at hit
  split at hit
  · rename_i lt
    split at hit
    · exact vals _ _ hit
    · rename_i fixed
      rw [returned.1.frozen i lt fixed]
      exact params _ _ hit
  · contradiction

theorem current_bound (g : Fn) (params : Bound xs n) (vals : Bound ports n) :
    Bound (current g xs ports) n := by
  intro i t hit
  unfold current at hit
  split at hit
  · split at hit
    · exact vals _ _ hit
    · exact params _ _ hit
  · contradiction

theorem effects_sound {ts : List Term} (params : Vars xs old ρ) (b : Bound xs n)
    (vals : Vars ports (outputs out v) ρ) (bound : Bound ports n)
    (returned : post g old out v)
    (read : g.base.ensures.mapM (expr (pair xs (current g xs ports)) (reply g ports)) = some ts) :
    Holds ts ρ ∧ ∀ t ∈ ts, Within n t := by
  constructor
  · refine (expr_list (params.paired (current_vars params vals returned)) ?_ read).mp returned.2.2
    intro u h
    unfold reply at h
    split at h
    · rename_i ok
      rw [if_pos ok]
      exact vals 0 _ h
    · contradiction
  · refine expr_list_scoped (b.paired (current_bound g b bound)) ?_ read
    intro t h
    unfold reply at h
    split at h
    · exact bound 0 t h
    · contradiction


theorem each_of_map {A B : Type} {fn : A → Option B} {as : List A} {bs : List B}
    (ok : as.mapM fn = some bs) :
    (∀ a ∈ as, ∃ b, fn a = some b) ∧ (∀ b ∈ bs, ∃ a ∈ as, fn a = some b) := by
  induction as generalizing bs with
  | nil => simp at ok; simp [ok]
  | cons a more ih =>
    cases first : fn a <;> cases rest : more.mapM fn <;> simp [List.mapM_cons,first,rest] at ok
    subst bs
    obtain ⟨input,output⟩ := ih rest
    constructor
    · intro x m
      rcases List.mem_cons.mp m with rfl | later
      · exact ⟨_,first⟩
      · exact input x later
    · intro y m
      rcases List.mem_cons.mp m with rfl | later
      · exact ⟨_,List.mem_cons_self,first⟩
      obtain ⟨x,hit,eq⟩ := output y later
      exact ⟨_,List.mem_cons_of_mem _ hit,eq⟩

theorem equations_sound {ts : List Term} (loans : legal f.mutable g.params args dst = true)
    (returned : post g old out v)
    (scope : Scoped p.path) (real : Realizes p.path (resume args dst s out v) ρ)
    (vals : Vars ports (outputs out v) ρ) (bound : Bound ports p.path.decls.length)
    (ok : (links args dst).mapM (equation p.path.vars ports) = some ts) :
    ∀ t ∈ ts, t.holds ρ ∧ Within p.path.decls.length t := by
  intro t m
  obtain ⟨⟨j,k⟩,mem,eq⟩ := (each_of_map ok).2 t m
  cases a : p.path.vars j <;> cases b : ports k <;> simp [equation,a,b] at eq
  subst t
  have same := (link_value (s := s) loans returned mem).1
  rw [real.2.2 j _ a,(vals k _ b).1] at same
  exact ⟨by simp [Term.holds,Term.val,Option.some.inj same],scope.2 j _ a,bound k _ b⟩

end Makoto.S1.Mutable
