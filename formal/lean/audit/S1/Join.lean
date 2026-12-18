import Generator

/- The rules-2 join in Ukehi symex.rs. Surviving arms share the
incoming history and all their binders use one allocation space.
The prefix of the valuation is immutable, including old parameters. -/
namespace Makoto.S1.Join

variable {A V : Type} {n : Nat}

abbrev Store (A : Type) := Nat → Option A
abbrev Valuation (A : Type) := Nat → A
abbrev Fact (A : Type) := Valuation A → Prop
abbrev Prior (A : Type) (n : Nat) := (Fin n → A) → Prop

def restrict (n : Nat) (ρ : Valuation A) : Fin n → A := fun i => ρ i

structure Edge (A : Type) (n : Nat) where
  guard : Prior A n
  learned : List (Prior A n)
  current : Nat → Option (Fin n)

inductive Plan (n : Nat) where
  | absent
  | same (version : Fin n)
  | fresh
  deriving DecidableEq

def plan (edges : List (Edge A n)) (i : Nat) : Plan n :=
  match edges with
  | [] => .absent
  | e :: es =>
    match e.current i with
    | none => .absent
    | some j =>
      if es.all (fun a => (a.current i).isSome) then
        if es.all (fun a => a.current i == some j) then .same j else .fresh
      else .absent

variable {edges : List (Edge A n)} {e : Edge A n} {i w : Nat}

theorem initialized (member : e ∈ edges) (init : plan edges i ≠ .absent) :
    ∃ j, e.current i = some j := by
  cases edges with
  | nil => contradiction
  | cons a rest =>
    cases h : a.current i with
    | none => simp [plan,h] at init
    | some j =>
      have all : rest.all (fun x => (x.current i).isSome) = true := by
        cases bad : rest.all (fun x => (x.current i).isSome) with
        | true => rfl
        | false => simp [plan,h,bad] at init
      rcases List.mem_cons.mp member with rfl | mem
      · exact ⟨_,h⟩
      · exact Option.isSome_iff_exists.mp (List.all_eq_true.mp all _ mem)

theorem shared {j : Fin n} (member : e ∈ edges) (same : plan edges i = .same j) :
    e.current i = some j := by
  cases edges with
  | nil => contradiction
  | cons a rest =>
    cases h : a.current i with
    | none => simp [plan,h] at same
    | some v =>
      simp only [plan,h] at same
      split at same <;> try contradiction
      split at same <;> try contradiction
      rename_i agree
      cases same
      rcases List.mem_cons.mp member with rfl | mem
      · exact h
      · exact eq_of_beq (List.all_eq_true.mp agree _ mem)

def needs (edges : List (Edge A n)) (i : Nat) := decide (plan edges i = .fresh)
def slots (edges : List (Edge A n)) (w : Nat) :=
  (List.range w).filter (needs edges)
def index (edges : List (Edge A n)) (i : Nat) := n + (slots edges i).length

/-- A dense increasing-local allocation. Its inverse recovers the
original slot, so two distinct fresh locals can never share a name. -/
theorem inverse (valid : i < w) (fresh : plan edges i = .fresh) :
    (slots edges w)[index edges i - n]? = some i := by
  have take : needs edges i = true := by simp [needs,fresh]
  have shape : ∃ tail, slots edges w = slots edges i ++ (i :: tail) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show i.succ ≤ w from valid)
    unfold slots
    rw [List.range_add,List.range_succ,List.filter_append,List.filter_append]
    simp [take]
  obtain ⟨tail,h⟩ := shape
  rw [h,index,Nat.add_sub_cancel_left,List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem distinct {j : Nat} (hi : i < w) (hj : j < w) (a : plan edges i = .fresh)
    (b : plan edges j = .fresh) (eq : index edges i = index edges j) : i = j := by
  have h := inverse hi a
  rw [eq,inverse hj b] at h
  exact (Option.some.inj h).symm

def output (edges : List (Edge A n)) (i : Nat) : Option Nat :=
  match plan edges i with
  | .absent => none
  | .same j => some j.val
  | .fresh => some (index edges i)

def selected (a : Edge A n) (ρ : Valuation A) := a.guard (restrict n ρ)

def equation (edges : List (Edge A n)) (i : Nat) (a : Edge A n) : Fact A :=
  fun ρ => selected a ρ → ∃ j, a.current i = some j ∧ ρ (index edges i) = ρ j

/-- Only structurally normal arms belong in edges. A false disjunction
blocks continuation when there are none. -/
def facts (edges : List (Edge A n)) (w : Nat) : List (Fact A) :=
  [fun ρ => ∃ a ∈ edges, selected a ρ] ++
  edges.flatMap (fun a => a.learned.map (fun h ρ => selected a ρ → h (restrict n ρ))) ++
  (slots edges w).flatMap (fun i => edges.map (equation edges i))

def Matches (w : Nat) (s : Store A) (ρ : Valuation A) (layout : Nat → Option Nat) :=
  ∀ i, i < w → ∀ j, layout i = some j → s i = some (ρ j)

structure Arrived (edges : List (Edge A n)) (w : Nat) (s : Store A) (ρ : Valuation A)
    (e : Edge A n) : Prop where
  member : e ∈ edges
  taken : selected e ρ
  exclusive : ∀ a ∈ edges, selected a ρ → a = e
  learned : ∀ h ∈ e.learned, h (restrict n ρ)
  current : ∀ i, i < w → ∀ j, e.current i = some j → s i = some (ρ j)

def extend (edges : List (Edge A n)) (w : Nat) (s : Store A) (ρ : Valuation A) :
    Valuation A := fun j =>
  if j < n then ρ j
  else ((slots edges w)[j-n]?.bind s).getD (ρ j)

theorem history (edges : List (Edge A n)) (w : Nat) (s : Store A) (ρ : Valuation A) :
    restrict n (extend edges w s ρ) = restrict n ρ := by
  funext j
  exact if_pos j.isLt

variable {s : Store A} {ρ : Valuation A}

private theorem write (entry : Arrived edges w s ρ e) (hi : i < w)
    (fresh : plan edges i = .fresh) :
    s i = some (extend edges w s ρ (index edges i)) := by
  obtain ⟨j,cur⟩ := initialized entry.member (by rw [fresh]; simp)
  have h := entry.current i hi j cur
  have later : ¬index edges i < n := by unfold index; omega
  simp [extend,later,inverse hi fresh,h]

theorem join (entry : Arrived edges w s ρ e) :
    ∃ σ, restrict n σ = restrict n ρ ∧ Matches w s σ (output edges) ∧
      ∀ f ∈ facts edges w, f σ := by
  let σ := extend edges w s ρ
  have old : restrict n σ = restrict n ρ := history _ _ _ _
  have only : ∀ a ∈ edges, selected a σ → a = e := by
    intro a member h
    exact entry.exclusive a member (by simpa only [selected,old] using h)
  refine ⟨σ,old,?_,?_⟩
  · intro i hi j out
    unfold output at out
    cases h : plan edges i <;> rw [h] at out
    · contradiction
    · rename_i k
      cases out
      exact (entry.current i hi k (shared entry.member h)).trans
        (congrArg some (congrFun old.symm k))
    · cases out
      exact write entry hi h
  · intro f mem
    simp only [facts,List.mem_append,List.mem_singleton,List.mem_flatMap,List.mem_map] at mem
    rcases mem with ((rfl | ⟨a,ha,g,hg,rfl⟩) | ⟨i,hi,a,ha,rfl⟩)
    · exact ⟨e,entry.member,by simpa only [selected,old] using entry.taken⟩
    · intro taken
      cases only a ha taken
      rw [old]
      exact entry.learned g hg
    · intro taken
      cases only a ha taken
      obtain ⟨lt,need⟩ := List.mem_filter.mp hi
      have ok := List.mem_range.mp lt
      have fresh : plan edges i = .fresh := of_decide_eq_true need
      obtain ⟨j,cur⟩ := initialized entry.member (by rw [fresh]; simp)
      refine ⟨j,cur,?_⟩
      exact (Option.some.inj ((write entry ok fresh).symm.trans (entry.current i ok j cur))).trans
        (congrFun old.symm j)

/-- A single verification of the suffix under the exported facts suffices
for every arriving edge, including arms with conflicting historical facts. -/
theorem continuation (entry : Arrived edges w s ρ e) (p : Program (Store A) V)
    (caller : Nat × Store A) (body : Code (Store A) V) (q : Post (Store A) V)
    (verified : ∀ σ, restrict n σ = restrict n ρ → Matches w s σ (output edges) →
      (∀ f ∈ facts edges w, f σ) → Forward.establishes (Forward.emit p caller body) q s) :
    wp p caller body q s := by
  obtain ⟨σ,old,layout,exported⟩ := join entry
  exact (Forward.exact_wp _ _ _ _ _).mp (verified σ old layout exported)

private def yes : Edge Nat 3 :=
  ⟨fun v => v 0 = 1,[fun v => v 1 = 11],fun i => if i = 2 then some 0 else some 1⟩
private def no : Edge Nat 3 :=
  ⟨fun v => v 0 ≠ 1,[fun v => v 2 = 22],
    fun i => if i = 1 then none else if i = 2 then some 0 else some 2⟩

-- Drop a one-sided initialization, retain a common version and allocate
-- the two differing ones consecutively above the historical prefix.
example : (List.range 4).map (output [yes,no]) = [some 3,none,some 0,some 4] := by decide
example : slots [yes] 4 = [] := by decide

-- The dead arm's equation and learned fact are both false if unguarded.
private def valuation : Valuation Nat := fun i => if i = 0 then 1 else if i = 2 then 0 else 11
example : (∀ f ∈ facts [yes,no] 4, f valuation) ∧ valuation 3 ≠ valuation 2 := by
  have h : slots [yes,no] 4 = [0,3] := by decide
  rw [facts,h]
  simp [yes,no,or_imp,forall_and,equation,selected,restrict,valuation]
  all_goals decide +kernel

example (v : Valuation A) : ¬ (∀ f ∈ facts ([] : List (Edge A n)) w, f v) := by
  simp [facts]

end Makoto.S1.Join
