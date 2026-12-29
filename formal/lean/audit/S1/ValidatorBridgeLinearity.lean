import SchemaSyntax

/-! The component search behind E0925. Each branch removes the current
    type identifier from its own list of remaining names. The corresponding
    reachability judgment permits arbitrary repeated visits, so the proof
    must justify both the cycle cut and the bound on table lookups. -/
namespace Makoto.S1.ValidatorBridge.Linearity
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Walk through the unary executable type constructors. Tasks themselves
    are linear. Specification containers have no executable fields. -/
def peel : Ty → Ty
  | .Option t | .Array t _ | .Slice t | .Box t | .Vec t | .Shared t | .Mutex t
  | .Atomic t => peel t
  | t => t

def key (t : Ty) : Option Nat :=
  match peel t with
  | .Struct i | .Enum i | .Refined i => some i
  | _ => none

def marked (p : Program) (t : Ty) : Bool :=
  match peel t with
  | .Task _ => true
  | .Struct i => match p.types[i]? with
    | some (.Struct d) => d.linear
    | _ => false
  | _ => false

def row (p : Program) (i : Nat) : List Ty :=
  match p.types[i]? with
  | some (.Struct d) => d.fields.map (·.ty)
  | some (.Enum d) => d.payloads.flatten
  | some (.Refine d) => [d.base]
  | none => []

def visit (p : Program) : Nat → List Nat → Ty → Bool
  | 0,_,t => marked p t
  | fuel+1,remaining,t =>
    marked p t || (key t).any fun i =>
      remaining.contains i && (row p i).any (visit p fuel (remaining.erase i))

def check (p : Program) (t : Ty) : Bool :=
  visit p p.types.length (List.range p.types.length) t

/-- Length counts edges into the named type table, regardless of the
    depth of a wrapper. No acyclicity or table formation premise. -/
inductive Path (p : Program) : Ty → Nat → Prop where
  | direct {t} : marked p t = true → Path p t 0
  | step {t i u n} : key t = some i → u ∈ row p i → Path p u n → Path p t (n+1)

def Linear (p : Program) (t : Ty) : Prop := ∃ n, Path p t n

variable {p : Program} {t u : Ty} {n i fuel : Nat} {remaining : List Nat}

theorem unfoldLinear : Linear p t ↔ marked p t = true ∨
    ∃ i, key t = some i ∧ ∃ u ∈ row p i, Linear p u := by
  constructor
  · rintro ⟨n,path⟩
    cases path with
    | direct mark => exact .inl mark
    | step h m sub => exact .inr ⟨_,h,_,m,_,sub⟩
  · rintro (mark | ⟨_,h,_,m,_,sub⟩)
    · exact ⟨_,.direct mark⟩
    · exact ⟨_,.step h m sub⟩

theorem found (yes : visit p fuel remaining t = true) :
    ∃ n, n ≤ fuel ∧ Path p t n := by
  induction fuel generalizing remaining t with
  | zero => exact ⟨0,Nat.le_refl _,.direct yes⟩
  | succ fuel ih =>
    simp only [visit,Bool.or_eq_true,Option.any_eq_true,Bool.and_eq_true,List.contains_iff_mem,
      List.any_eq_true] at yes
    rcases yes with mark | ⟨_,h,_,_,m,sub⟩
    · exact ⟨0,Nat.zero_le _,.direct mark⟩
    obtain ⟨k,le,path⟩ := ih sub
    exact ⟨k+1,Nat.succ_le_succ le,.step h m path⟩

theorem shortest (path : Path p t n) :
    ∃ k, Path p t k ∧ ∀ m, m < k → ¬Path p t m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases shorter : ∃ k, k < n ∧ Path p t k
    · obtain ⟨k,lt,sub⟩ := shorter
      exact ih k lt sub
    exact ⟨n,path,fun m lt sub => shorter ⟨m,lt,sub⟩⟩

/-- All rows that lead to the goal in fewer than n further steps are
    still available. The current row cannot be needed again. If it were,
    jumping straight to that suffix would shorten the given path. -/
theorem available (path : Path p t n) (minimal : ∀ m, m < n → ¬Path p t m)
    (left : ∀ j v k, v ∈ row p j → k < n → Path p v k → j ∈ remaining)
    (room : remaining.length ≤ fuel) : visit p fuel remaining t = true := by
  induction path generalizing remaining fuel with
  | direct mark => cases fuel <;> simp [visit,mark]
  | @step t i u n h m sub ih =>
    have active := left i u n m (Nat.lt_succ_self n) sub
    have more : 0 < remaining.length := List.length_pos_of_mem active
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [visit,Bool.or_eq_true,Option.any_eq_true,Bool.and_eq_true,List.contains_iff_mem,
        List.any_eq_true]
      refine .inr ⟨i,h,active,u,m,ih ?_ ?_ ?_⟩
      · intro k lt shorter
        exact minimal _ (Nat.succ_lt_succ lt) (.step h m shorter)
      · intro j v k atRow lt shorter
        have fresh : j ≠ i := by
          rintro rfl
          exact minimal _ (Nat.succ_lt_succ lt) (.step h atRow shorter)
        exact (List.mem_erase_of_ne fresh).mpr
          (left j v k atRow (Nat.lt_succ_of_lt lt) shorter)
      · rw [List.length_erase_of_mem active]; omega

theorem check_iff : check p t = true ↔ Linear p t := by
  constructor
  · intro yes
    obtain ⟨n,_,path⟩ := found yes
    exact ⟨n,path⟩
  · rintro ⟨n,path⟩
    obtain ⟨_,sub,small⟩ := shortest path
    refine available sub small ?_ (by simp)
    intro j v k member _ _
    apply List.mem_range.mpr
    apply Nat.lt_of_not_ge
    intro out
    simp [row,List.getElem?_eq_none out] at member

#print axioms check_iff
end Makoto.S1.ValidatorBridge.Linearity
