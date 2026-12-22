import DispatchSufficient
import GridModels

/-! A request gives each root a constant byte, either zero or 255.
Declining allocations realizes an arbitrary prefix without changing
these bytes. Only root lengths are needed to probe a granted call. -/
namespace Makoto.S1.Dispatch
open Projection
open Multi (Cell Fills fills_cons fills_append bit scalar)
open Forest (Cursor Piece size Lengths modified choices_iff after_iff join_iff merge)
open Chain (pick)

abbrev Palette := Nat → Bool
def dye (f : Palette) (r : Nat) := if f r then 0 else 255
def color (f : Palette) (ns : List Nat) (r : Nat) := Grid.paint (dye f r) (size ns r)
def cells (f : Palette) (ns js : List Nat) : List Cell := js.map fun r => { bytes := color f ns r }
def Painted (ρ : Env) (f : Palette) (ns : List Nat) (rs : Nat → Nat) :=
  ∀ j, j < ns.length → ρ.lists (rs j) = color f ns j

structure Inputs (q : Shape) (ρ : Env) : Prop where
  i : ρ.ints q.sizes.length = ↑q.l
  x : ρ.ints (q.sizes.length+1) = 0
  j : ρ.ints (q.sizes.length+2) = ↑q.m

variable {ρ : Env} {q : Shape} {ns js : List Nat} {f : Palette} {s : Cursor}
  {i u r j k t : Nat} {g : Forest.Call} {a b d : Piece}

theorem dye_small (f : Palette) (j : Nat) : dye f j < 256 := by unfold dye; split <;> decide

theorem dye_cmp (lo : 0 < t) (hi : t < 256) : decide ((dye f r : Int) < ↑t) = f r := by
  unfold dye
  cases h : f r <;> simp <;> omega

theorem Painted.lengths (h : Painted ρ f ns s.root) : Lengths ρ ns s.root := by
  intro j lt
  rw [h j lt,color,Grid.paint,List.length_replicate]

theorem cells_at (h : Fills ρ u (cells f ns js)) (mem : j ∈ js) :
    ρ.lists (u + js.idxOf j) = color f ns j := by
  have atJ : js[js.idxOf j]? = some j := by
    clear h
    induction js with
    | nil => contradiction
    | cons x xs ih =>
      by_cases eq : j = x
      · simp [eq]
      · simp [List.idxOf_cons,show (x == j) = false by simp [Ne.symm eq],ih (by simpa [eq] using mem)]
  exact (h (js.idxOf j) {bytes := color f ns j}
    (by simp only [cells,List.getElem?_map,atJ]; rfl)).2.2

def Skip (q : Shape) (f : Palette) (i k : Nat) (s : Cursor) (p : Piece) :=
  ∃ xs : List Cell, s.base + xs.length = p.next.base ∧
    ∀ (ρ : Env) (u : Nat), p.next.base ≤ u → Inputs q ρ → ρ.ints i = ↑k →
      Painted ρ f q.sizes s.root → Fills ρ s.base xs →
      Holds (pick ρ u) p.facts ∧ Painted ρ f q.sizes p.next.root

theorem Skip.seq (h : Skip q f i k s a) (tail : Skip q f i k a.next b) :
    Skip q f i k s (a.seq b) := by
  obtain ⟨xs,width,f⟩ := h
  obtain ⟨ys,len,t⟩ := tail
  refine ⟨xs ++ ys,by simp only [List.length_append,← Nat.add_assoc,width,len,Piece.seq],?_⟩
  intro τ v after inputs idx roots lay
  obtain ⟨l,r⟩ := fills_append.mp lay
  rw [width] at r
  change b.next.base ≤ v at after
  obtain ⟨prefix₀,out⟩ := f τ v (by omega) inputs idx roots l
  obtain ⟨more,last⟩ := t τ v after inputs idx out r
  exact ⟨holds_append.mpr ⟨prefix₀,more⟩,last⟩

theorem single_skip (ok : g.Bounded q.sizes.length) : Skip q f i k s (s.single q.sizes.length i g) := by
  let x := color f q.sizes g.a.root
  let y := color f q.sizes g.c.root
  let pair : List Cell := if g.a.root < g.c.root then [{bytes := x},{bytes := y}]
    else [{bytes := y},{bytes := x}]
  refine ⟨List.replicate 19 (scalar 0) ++ pair,?_,?_⟩
  · simp only [List.length_append,List.length_replicate,pair]
    split <;> rfl
  intro τ v after _ _ roots lay
  change s.base+21 ≤ v at after
  have e : (pick τ v).options s.base = none := by
    simp [pick]; omega
  have off : (pick τ v).options (s.base+1) = none := by
    simp [pick]; omega
  have slots := (fills_append.mp lay).2
  rw [List.length_replicate] at slots
  have pairOk : τ.lists (g.left (s.base+19)) = x ∧
      τ.lists (g.right (s.base+19)) = y := by
    unfold pair at slots
    split at slots
    · rename_i h
      simp only [fills_cons] at slots
      simpa [Forest.Call.left,Forest.Call.right,h] using And.intro slots.1.2.2 slots.2.1.2.2
    · rename_i h
      simp only [fills_cons] at slots
      simpa [Forest.Call.left,Forest.Call.right,h] using And.intro slots.2.1.2.2 slots.1.2.2
  obtain ⟨a,c⟩ := pairOk
  constructor
  · apply after_iff.mpr
    refine ⟨⟨?_,fun on => False.elim (on off)⟩,?_,?_⟩
    · simp [Cursor.alloc,holds_cons,holds_nil,E.eval,e,off]
    · exact ⟨fun on => False.elim (on off),fun _ => a.trans (roots _ ok.1.1).symm⟩
    · exact ⟨fun on => False.elim (on off),fun _ => c.trans (roots _ ok.2.2.1.1).symm⟩
  · intro j hj
    simp only [Cursor.single,Cursor.step]
    split
    · subst j; exact a
    split
    · subst j; exact c
    exact roots _ hj

end Makoto.S1.Dispatch
