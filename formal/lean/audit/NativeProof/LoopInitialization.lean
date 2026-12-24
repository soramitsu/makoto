import audit.NativeProof.LoopCut

/- The initialization summary records one optional bit transfer per local.
   A missing key preserves the incoming bit. A false key kills it, and
   a true key generates it. The control proof needs a sound summary of
   one successful iteration, not an induction hypothesis supplied for
   every reached state. -/
namespace NativeProof.LoopInitialization
open NativeProof.LoopCut
set_option autoImplicit false

abbrev Bit := Option Bool
abbrev Mask := Nat → Bit

def applyBit (b : Bit) (x : Bool) := b.getD x
def sequence (a b : Bit) := b.orElse (fun _ => a)

/-- Pointwise retain and extend in Rust's Mask::meet. -/
def intersect (a b : Bit) : Bit :=
  let retained := if a == some true && b != some true then none else a
  if b == some false then some false else retained

def keeps (a : Bit) := a != some false

theorem sequencing (a b : Bit) (x : Bool) :
    applyBit (sequence a b) x = applyBit b (applyBit a x) := by
  cases b <;> rfl

theorem meeting (a b : Bit) (x : Bool) :
    applyBit (intersect a b) x = (applyBit a x && applyBit b x) := by
  cases a with
  | none => cases b with
    | none => cases x <;> rfl
    | some v => cases v <;> cases x <;> rfl
  | some u =>
    cases b with
    | none => cases u <;> cases x <;> rfl
    | some v => cases u <;> cases v <;> rfl

theorem live (b : Bit) : keeps b = applyBit b true := by
  cases b with
  | none => rfl
  | some v => cases v <;> rfl

def pre (edges : List Mask) : Mask :=
  edges.foldr (fun m a l => intersect (a l) (m l)) (fun _ => none)

theorem incoming (edges : List Mask) (l : Nat) (x : Bool) :
    applyBit (pre edges l) x = true ↔ x = true ∧ ∀ m ∈ edges, applyBit (m l) x = true := by
  induction edges with
  | nil => simp [pre,applyBit]
  | cons m ms ih =>
    change applyBit (intersect (pre ms l) (m l)) x = true ↔ _
    simp only [meeting,Bool.and_eq_true_iff,ih,List.forall_mem_cons]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩

theorem fixed (edges : List Mask) (l : Nat) (x : Bool) :
    applyBit (pre edges l) (applyBit (pre edges l) x) = applyBit (pre edges l) x := by
  cases pre edges l <;> rfl

theorem allBackEdges (edges : List Mask) (l : Nat) :
    keeps (pre edges l) = true ↔ ∀ m ∈ edges, keeps (m l) = true := by
  simp only [live,incoming,true_and]

variable {V : Type} {head body : List Stmt} {c : Operand} {σ s : State V}

def Covers (edges : List Mask) (head : List Stmt) (c : Operand) (body : List Stmt)
    (σ : State V) :=
  ∀ u v w, Reaches head c body σ u → Block u head (some v) → Block (take v c) body (some w) →
    ∃ m ∈ edges, ∀ l, applyBit (m l) (u l).isSome → (w l).isSome

theorem initialized {edges : List Mask} (summary : Covers edges head c body σ)
    (path : Reaches head c body σ s) (l : Nat) (initial : (σ l).isSome)
    (keep : keeps (pre edges l)) : (s l).isSome := by
  induction path with
  | start => exact initial
  | @iterate u v w earlier h b ih =>
    obtain ⟨m,mem,step⟩ := summary u v w earlier h b
    have ready := (allBackEdges edges l).mp keep m mem
    exact step l (by rw [ih,← live]; exact ready)

theorem cutWithMask {edges : List Mask} (summary : Covers edges head c body σ)
    (valid : ValidCond c) (mods : List Nat) (distinct : mods.Nodup)
    (cover : ∀ l, Cut head body l → l ∈ mods)
    (S : Sym V) (ρ₀ : Valuation V) (sim : Sim ρ₀ S σ) (inScope : Scoped S)
    (path : Reaches head c body σ s) :
    ∃ ρ, (∀ b < S.next, ρ b = ρ₀ b) ∧
      Sim ρ (cutState (fun l => keeps (pre edges l)) S mods) s ∧
      Scoped (cutState (fun l => keeps (pre edges l)) S mods) := by
  apply cut_reaches valid _ mods distinct cover S ρ₀ σ s sim inScope path
  intro l _ selected present
  apply initialized summary path l _ selected
  obtain ⟨v,bound⟩ := Option.isSome_iff_exists.mp present
  rw [sim.2 l v bound]
  rfl

#print axioms sequencing
#print axioms meeting
#print axioms fixed
#print axioms allBackEdges
#print axioms initialized
#print axioms cutWithMask
end NativeProof.LoopInitialization
