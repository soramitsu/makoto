import Rules

/-! A hole is a dropped place. Its path begins with a local number,
then one index for each struct field. A path in the definite set
is vacant on every incoming edge. A path in the possible set blocks
reads even if its value was dropped on just one edge.

The model keeps absent roots as holes at depth one. The validator
encodes those two bits in whole and maybe. A possibly absent root
cannot be the target of a projected refill. -/
namespace Makoto.S1.Drops

abbrev Path := List Nat
abbrev Layout := List Path

structure Holes where
  possible : List Path
  definite : List Path
  deriving DecidableEq

def full : Holes := ⟨[],[]⟩

def merge (a b : Holes) : Holes :=
  ⟨a.possible ++ b.possible, a.definite.filter (· ∈ b.definite)⟩

def Covered (paths : List Path) (q : Path) : Prop := ∃ p ∈ paths, p <+: q

-- Counters are proof observations. Each newly installed owner must be
-- matched by one release or by the single owner still in the slot.
structure Cell where
  live : Bool
  installed : Nat
  released : Nat
  deriving DecidableEq

abbrev Store := Path → Cell

def Balanced (x : Cell) := x.installed = x.released + x.live.toNat

structure Models (layout : Layout) (h : Holes) (s : Store) : Prop where
  possible : ∀ q ∈ layout, (s q).live = false → Covered h.possible q
  definite : ∀ q ∈ layout, Covered h.definite q → (s q).live = false
  balance : ∀ q ∈ layout, Balanced (s q)
  included : h.definite ⊆ h.possible

variable {layout : Layout} {s t : Store} {h a b : Holes} {p q : Path}

def initial : Store := fun _ => ⟨true,1,0⟩

theorem initialized : Models layout full initial :=
  ⟨fun _ _ h => by contradiction, fun _ _ h => by simp [Covered,full] at h,
   fun _ _ => rfl,List.Subset.refl _⟩

theorem merged (h : Models layout a s ∨ Models layout b s) :
    Models layout (merge a b) s := by
  constructor
  · intro q m off
    rcases h with l | r
    · obtain ⟨p,hit,pre⟩ := l.possible q m off
      exact ⟨p,List.mem_append_left _ hit,pre⟩
    · obtain ⟨p,hit,pre⟩ := r.possible q m off
      exact ⟨p,List.mem_append_right _ hit,pre⟩
  · rintro q m ⟨p,hit,pre⟩
    obtain ⟨l,r⟩ := List.mem_filter.mp hit
    exact h.elim (fun x => x.definite q m ⟨p,l,pre⟩)
      (fun x => x.definite q m ⟨p,of_decide_eq_true r,pre⟩)
  · exact h.elim Models.balance Models.balance
  · intro p hit
    obtain ⟨l,r⟩ := List.mem_filter.mp hit
    exact h.elim (fun x => List.mem_append_left _ (x.included l))
      (fun x => List.mem_append_right _ (x.included (of_decide_eq_true r)))

-- The two bits at a root when a struct collapses. A possibly vacant
-- root disables projected use, but it can still owe a destructor.
def whole (h : Holes) (p : Path) : Bool := decide (p ∉ h.possible)
def maybe (h : Holes) (p : Path) : Bool := decide (p ∉ h.definite)

theorem root_join :
    whole (merge a b) p = (whole a p && whole b p) ∧
    maybe (merge a b) p = (maybe a p || maybe b p) := by
  by_cases x : p ∈ a.definite <;> by_cases y : p ∈ b.definite <;>
    simp [whole,maybe,merge,x,y]

def clearBelow (p : Path) (ps : List Path) : List Path := ps.filter (fun r => ¬ p <+: r)

theorem clear_iff {ps : List Path} : q ∈ clearBelow p ps ↔ q ∈ ps ∧ ¬ p <+: q := by
  simp [clearBelow]

def children (p : Path) (n : Nat) : List Path :=
  (List.range n).map (fun i => p ++ [i])

-- Every leaf below p belongs to a declared child of p.
def Subtree (layout : Layout) (p : Path) (n : Nat) : Prop :=
  ∀ q ∈ layout, p <+: q → Covered (children p n) q

def collapse (h : Holes) (p : Path) (n : Nat) : Option Holes := do
  let fields := children p n
  guard (0 < n && fields.all (· ∈ h.possible))
  let rest := clearBelow p h.definite
  return ⟨p :: clearBelow p h.possible,
    if fields.all (· ∈ h.definite) then p :: rest else rest⟩

theorem collapsed {n : Nat} (typed : Subtree layout p n)
    (ok : collapse a p n = some b) (input : Models layout a s) : Models layout b s := by
  simp only [collapse,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨_,_,rfl⟩ := ok
  constructor
  · intro q m off
    obtain ⟨r,hit,below⟩ := input.possible q m off
    by_cases d : p <+: r
    · exact ⟨p,List.mem_cons_self,d.trans below⟩
    · exact ⟨r,List.mem_cons_of_mem _ (clear_iff.mpr ⟨hit,d⟩),below⟩
  · rintro q m ⟨r,hit,below⟩
    dsimp only at hit
    split at hit
    · rename_i all
      rcases List.mem_cons.mp hit with rfl | kept
      · obtain ⟨u,child,d⟩ := typed q m below
        exact input.definite q m ⟨u,of_decide_eq_true (List.all_eq_true.mp all u child),d⟩
      · exact input.definite q m ⟨r,(clear_iff.mp kept).1,below⟩
    · exact input.definite q m ⟨r,(clear_iff.mp hit).1,below⟩
  · exact input.balance
  · intro q hit
    have kept (mem : q ∈ clearBelow p a.definite) :
        q ∈ clearBelow p a.possible := by
      obtain ⟨r,d⟩ := clear_iff.mp mem
      exact clear_iff.mpr ⟨input.included r,d⟩
    dsimp only at hit
    split at hit
    · exact List.mem_cons.mpr ((List.mem_cons.mp hit).imp_right kept)
    · exact List.mem_cons_of_mem _ (kept hit)

def clear (h : Holes) (p : Path) : Bool :=
  h.possible.all fun r => ¬(p <+: r ∨ r <+: p)

def refillable (h : Holes) (p : Path) : Bool :=
  decide (p ∈ h.definite) && h.possible.all fun r => ¬(r <+: p ∧ r ≠ p)

theorem live (input : Models layout h s) (ok : clear h p = true)
    (m : q ∈ layout) (below : p <+: q) : (s q).live = true := by
  cases eq : (s q).live with
  | true => rfl
  | false =>
    obtain ⟨r,hit,d⟩ := input.possible q m eq
    exact (of_decide_eq_true (List.all_eq_true.mp ok r hit)
      (List.prefix_or_prefix_of_prefix below d)).elim

theorem vacant (input : Models layout h s) (ok : refillable h p = true)
    (m : q ∈ layout) (below : p <+: q) : (s q).live = false :=
  input.definite q m ⟨p,of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1,below⟩

theorem no_ancestor (ok : refillable h p = true) (mem : q ∈ h.possible)
    (below : q <+: p) : q = p := by
  have dis := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 q mem)
  exact Decidable.byContradiction fun ne => dis ⟨below,ne⟩

end Makoto.S1.Drops
